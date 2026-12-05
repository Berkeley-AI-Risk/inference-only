(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailroot-the-final-square-sum-and-root-follow-the-fitted-controller
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp i) (< i 656) (unsigned-byte-p 7 pos)) (ts-midrms-step 90 i 0 pos pos)))
  (equal (getpropc 'ts-tailroot-one-uncancelled-clock-preserves-both-engines-and-the-fault-flags
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp i) (< i 656) (unsigned-byte-p 7 pos)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 i 0 pos pos) p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
    (ts-tailroot-state-p (ts-midrms-coordinate 90 (1+ i) 0 pos pos) q (ts-row-state-after prior p))))
  (equal (getpropc 'ts-tailroot-one-entry-determines-the-engines-and-fault-flags-through-the-final-root
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (<= n 656) (unsigned-byte-p 7 pos)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-tailroot-state-p (ts-midrms-coordinate 90 n 0 pos pos) (nth n pins) (ts-mp-state-at n pins prior))))
  (equal (getpropc 'ts-tailroot-the-656-clock-square-sum-and-root-supply-the-final-gain-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-mp-state-at 656 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 656 pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape))
   (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 656 pins) after))))
  (equal (getpropc 'ts-tailroot-one-trained-normalizer-entry-supplies-all-10384-square-sum-root-and-gain-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 10384 pins prior)
      (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 0 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape))
    (ts-fin-gain-ready-p pins prior)))
  (equal (getpropc 'ts-tailroot-the-690146-clock-token-theorem-uses-the-trained-activation-and-engines-at-final-normalization-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-tailroot-state-p (ts-midrms-coordinate 90 0 0 pos pos) (nth 410384 raw) (ts-mp-state-at 410384 raw start))
     (ts-ref-x-ram-agrees-p (ts-mp-state-at 410384 raw start) out tape)
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-final-root-to-gain-history-events-match)
