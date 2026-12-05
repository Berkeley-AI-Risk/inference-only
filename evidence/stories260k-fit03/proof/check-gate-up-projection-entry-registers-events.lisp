(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ff-frame-the-two-projections-preserve-the-sum-operand-latch
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-ff-frame-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env))))
  (equal (getpropc 'ts-ff-frame-the-two-projections-preserve-both-zero-divider-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-div-safe-flags-p (ts-qn-env p prior)))
   (ts-div-safe-flags-p (ts-factor-rising-env p q prior))))
  (equal (getpropc 'ts-ff-frame-the-sum-operand-reads-only-the-starting-register
                   'acl2::untranslated-theorem nil (w state))
         '(equal (svex-eval (ts-rms-ss t nil) (ts-qn-env p prior)) (ts-ff-frame-sum prior)))
  (equal (getpropc 'ts-ff-frame-the-fitted-clock-preserves-the-divider-flags-and-defined-sum-operand
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
               (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-ff-frame-aux-p prior))
    (ts-ff-frame-aux-p (ts-row-state-after prior p))))
  (equal (getpropc 'ts-ff-frame-the-entire-89440-clock-run-reaches-the-first-division-with-its-required-control-state
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
      (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
      (ts-nc-live-window-p 89440 pins prior) (ts-ff-frame-aux-p prior))
   (and (ts-ff-frame-aux-p out) (ts-ds-aligned-p (1+ pc) 0 0 ell pos limit (ts-mp-env-at 89440 pins prior))))))
  (equal (getpropc 'ts-ff-frame-the-whole-fixed-division-keeps-the-activation-lookup-latch
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior) (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-replay pins prior)) (ts-ff-frame-sum prior))))
  (equal (getpropc 'ts-ff-frame-the-eight-clip-clocks-retain-the-activation-entry-conditions
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(70 74)) (ts-fc-window-p 8 pc row pins prior) (ts-ff-frame-aux-p prior))
    (ts-ff-frame-aux-p (ts-mp-state-at 8 pins prior))))))

(in-package "ACL2")
(value-triple :sampled-fitted-gate-up-projection-entry-registers-events-match)
