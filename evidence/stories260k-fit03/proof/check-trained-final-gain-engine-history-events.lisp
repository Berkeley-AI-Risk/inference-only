(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tailgain-all-9728-final-gain-instruction-coordinates-use-the-fitted-controller
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728)) (ts-tailgain-layout i pos)))
  (equal (getpropc 'ts-tailgain-one-final-gain-clock-advances-the-controller-and-arithmetic-engines
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (ts-tailgain-coordinate i pos)) (next (ts-tailgain-coordinate (1+ i) pos)))
  (implies (and (unsigned-byte-p 7 pos) (natp i) (< i 9728) (ts-tailgain-state-p s p prior) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-engine-ready-p (ts-qn-env p prior)) (ts-tailgain-state-p next q (ts-row-state-after prior p))))))
  (equal (getpropc 'ts-tailgain-a-single-entry-establishes-engine-readiness-through-the-entire-final-gain-interval
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp n) (natp i) (natp k) (<= (+ i n) 9728) (unsigned-byte-p 7 pos)
    (ts-tailgain-state-p (ts-tailgain-coordinate i pos) (nth k pins) (ts-mp-state-at k pins prior))
    (ts-nc-live-window-p (+ k n) pins prior))
  (ts-run-contacts-p (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior))))
  (equal (getpropc 'ts-tailgain-the-entry-after-the-root-supplies-all-9728-final-gain-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 pos) (ts-nc-live-window-p 10384 pins prior)
      (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 656 pins) (ts-mp-state-at 656 pins prior)))
   (ts-fin-gain-ready-p pins prior)))
  (equal (getpropc 'ts-tailgain-the-690146-clock-trained-token-theorem-requires-only-one-final-gain-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((reset (ts-row-state-after powerup (list 0 first-rx))) (start (ts-row-replay prefix reset)) (before (ts-fj-layer-state 24 4 pos ram tape))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram (acl2::stories260k-fixed-rom) tape)) (scores (ts-head-maximum-reference-score-vector pos out tape))
        (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))) (cross (ts-mp-env-at 690145 raw start))
        (history (append prefix (ts-fb-ticks 689056 0 raw))) (words (ts-history-words-from-reset history reset)))
  (implies (and (bitp first-rx) (ts-link-core-history-p history reset)
     (unsigned-byte-p 7 pos) (ts-ref-x-ram-agrees-p start before tape) (ts-src-input-vector-agrees-p 55 start before tape)
     (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos pos) (nth 0 raw) start) (ts-nc-live-window-p 690146 raw start)
     (ts-tailgain-state-p (ts-tailgain-coordinate 0 pos) (nth 411040 raw) (ts-mp-state-at 411040 raw start))
     (equal (svex-eval (ts-control-phase-form) (ts-mp-env-at 424864 raw start)) 0))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1) (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-final-gain-engine-history-events-match)
