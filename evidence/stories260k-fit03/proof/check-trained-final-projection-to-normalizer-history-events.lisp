(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailout-a-projection-or-residual-clock-preserves-the-engines-and-faults-needed-for-final-normalization
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-outwalk-clock-p s)
      (ts-tailroot-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-tailroot-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p))))
  (equal (getpropc 'ts-tailout-the-last-98304-projection-and-residual-clocks-follow-one-controller-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-tailout-coordinate i pos)))
  (implies (and (natp i) (< i 98304) (unsigned-byte-p 7 pos))
   (and (ts-outwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-tailout-coordinate (1+ i) pos))))))
  (equal (getpropc 'ts-tailout-one-entry-controls-the-engines-through-the-last-projection-and-residual
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 98304) (unsigned-byte-p 7 pos)
     (ts-tailroot-state-p (ts-tailout-coordinate 0 pos) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-tailout-coordinate n pos) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-tailout-the-last-98304-clocks-deliver-the-final-normalization-controller-and-both-engines
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 98304 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 98304 pins prior)
      (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior))
    (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 98304 pins) after))))
  (equal (getpropc 'ts-tailout-the-trained-gate-vector-and-residual-supply-the-final-normalizer-on-the-original-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-fj-layer-state 39 4 pos ram tape)) (after (ts-mp-state-at 98304 pins prior))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 98304 pins prior)
        (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 0 pins) prior)) (ts-fp-safe-p prior)
        (ts-ref-x-ram-agrees-p prior before tape) (ts-src-input-vector-agrees-p 86 prior before tape))
   (and (ts-ref-x-ram-agrees-p after out tape) (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 98304 pins) after)))))
  (equal (getpropc 'ts-tailout-the-690146-clock-token-theorem-follows-from-the-post-activation-entry-and-its-trained-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (gate (ts-mp-state-at 312080 raw start)) (gated (ts-fj-layer-state 39 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-mc-aligned-p 84 0 0 0 4 pos pos (ts-qn-env (nth 312080 raw) gate)) (ts-fp-safe-p gate)
     (ts-ref-x-ram-agrees-p gate gated tape) (ts-src-input-vector-agrees-p 86 gate gated tape)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-final-projection-to-normalizer-history-events-match)
