(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailphase-any-live-clock-with-the-program-before-vocabulary-scoring-keeps-the-sampler-idle
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env p prior)) (after (ts-qn-env q (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-control-live-phase-p 0 nil env)
      (integerp (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99))
   (equal (svex-eval (ts-control-phase-form) after) 0))))
  (equal (getpropc 'ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-state-after prior (list rst rx)))) 0)))
  (equal (getpropc 'ts-tailphase-the-sampler-stays-idle-for-the-whole-model-prefix-before-scoring
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (ts-tailphase-first-pin pins q) prior)) 0))
   (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-replay pins prior))) 0)))
  (equal (getpropc 'ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
       (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
    (equal (svex-eval (ts-control-phase-form) (ts-qn-env q (ts-row-replay pins after))) 0))))
  (equal (getpropc 'ts-tailphase-from-a-decoded-step-the-trained-token-and-generator-successor-use-the-idle-phase-supplied-by-launch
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
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset) (unsigned-byte-p 7 pos)
      (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
      (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
      (ts-run-accepted-step-p rst rx launch-prior receiver regs transmitter cached) (<= cached (loghead 7 (1- (nth 5 regs))))
      (ts-run-before-head-p (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))) to-score) (ts-run-contacts-p to-score launched))
    (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
         (equal (list (svex-eval (ts-cdf-tape-payload) cross) (ts-last-stored-generator after)) (acl2::ts-sample scores table words))
         (equal (ts-last-stored-seed after) (ts-last-stored-seed (ts-mp-state-at 689056 raw start)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-request-sampler-idle-history-events-match)
