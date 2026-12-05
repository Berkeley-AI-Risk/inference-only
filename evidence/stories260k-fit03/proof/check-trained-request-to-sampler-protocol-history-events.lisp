(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailserial-the-protocol-sees-a-zero-row-and-payload-outside-the-crossing-phase
                   'acl2::untranslated-theorem nil (w state))
         '(let ((phase (svex-eval (ts-control-phase-form) env)))
  (implies (and (unsigned-byte-p 4 phase) (not (equal phase 9)))
     (and (equal (svex-eval (ts-settings-commit-row-field) env) 0) (equal (svex-eval (ts-link-commit-payload) env) 0)))))
  (equal (getpropc 'ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 1 (svex-eval (ts-control-core-busy-form) env))
       (unsigned-byte-p 4 (svex-eval (ts-control-phase-form) env)) (not (equal (svex-eval (ts-control-phase-form) env) 9)))
   (ts-link-core-inputs-p env)))
  (equal (getpropc 'ts-tailserial-all-clocks-of-the-pre-scoring-model-prefix-supply-the-serial-protocol-hypotheses
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (car pins) prior)) 0))
    (ts-link-core-history-p pins prior)))
  (equal (getpropc 'ts-tailserial-a-decoded-step-supplies-every-pre-scoring-clock-to-the-packet-parser
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
     (ts-link-core-history-p (cons (list rst rx) pins) prior))))
  (equal (getpropc 'ts-tailserial-protocol-qualification-of-adjacent-clock-histories
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-link-core-history-p (append a b) prior) (and (ts-link-core-history-p a prior) (ts-link-core-history-p b (ts-row-replay a prior)))))
  (equal (getpropc 'ts-tailserial-the-trained-token-and-generator-successor-need-no-pre-scoring-protocol-assumptions-after-the-accepted-step
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (launch-prior (ts-row-replay serial-prefix reset))
        (launched (ts-row-state-after launch-prior (list rst rx))) (start (ts-row-replay body-prefix launched))
        (prefix (append serial-prefix (cons (list rst rx) body-prefix))) (to-score (append body-prefix (ts-fb-ticks 424864 0 raw)))
        (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape))
        (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset))
        (cross (ts-mp-env-at 690145 raw start)) (after (ts-mp-state-at 690146 raw start)))
  (implies (and (bitp first-rx) (ts-link-core-history-p serial-prefix reset)
      (ts-link-core-history-p (ts-fb-ticks 264192 424864 raw) (ts-mp-state-at 424864 raw start)) (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
      (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-request-to-sampler-protocol-history-events-match)
