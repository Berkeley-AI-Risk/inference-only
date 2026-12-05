(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-inactive-step-entry-establishes-an-idle-sampler
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
          (equal (ts-inactive-phase pins (ts-row-state-after prior (list rst rx))) 0)))
  (equal (getpropc 'ts-inactive-the-sampler-stays-idle-through-the-pre-head-computation
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (equal (ts-inactive-phase pins prior) 0))
      (equal (ts-inactive-phase nil (ts-deadline-state-after pins prior)) 0)))
  (equal (getpropc 'ts-inactive-the-sampler-stays-idle-through-logit-clearing
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-row-edge-env (caar history) (cadar history) prior)))
  (implies (and (natp pos) (or (endp history) (ts-head-entry-clear-at-position-p env pos))
                (ts-head-entry-live-clear-window-p history prior pos) (equal (ts-inactive-phase history prior) 0))
           (equal (ts-inactive-phase nil (ts-row-replay history prior)) 0))))
  (equal (getpropc 'ts-inactive-sampler-is-idle-when-the-accepted-step-enters-scoring
                   'acl2::untranslated-theorem nil (w state))
         '(let ((start (ts-row-replay clears (ts-clearing-frame rst rx prior prefix))))
  (implies (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
           (equal (svex-eval (ts-control-phase-form) (ts-head-arithmetic-slot-env 0 scan start)) 0))))
  (equal (getpropc 'ts-inactive-accepted-step-starts-sampling-at-the-trained-score-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-sampler-idle-events-match)
