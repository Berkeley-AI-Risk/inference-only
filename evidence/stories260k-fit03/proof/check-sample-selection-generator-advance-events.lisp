(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-turn-the-generator-controls-during-a-live-sample
                   'acl2::untranslated-theorem nil (w state))
         '(let ((row (svex-eval (ts-sampler-current-row-form) env)))
  (implies (and (member-equal phase '(5 6 7 8 9)) (ts-control-live-phase-p phase t env)
                (or (not (equal phase 9)) (unsigned-byte-p 9 row)))
   (ts-rng-pattern-matches-p (ts-rng-branch-pattern
         (if (and (equal phase 9) (equal row 511)) :commit :hold)) (ts-rng-gate-fields) env))))
  (equal (getpropc 'ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (words (ts-rng-current-words env))
        (row (svex-eval (ts-sampler-current-row-form) env))
        (last (and (equal phase 9) (equal row 511)))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (member-equal phase '(5 6 7 8 9)) (ts-control-live-phase-p phase t env)
          (or (not (equal phase 9)) (unsigned-byte-p 9 row)) (or (not last) (ts-rng-words-p words)))
   (and (equal (ts-rng-configured-words after) (ts-rng-configured-words env))
        (equal (ts-rng-current-words after) (if last (acl2::ts-advance words) words))))))
  (equal (getpropc 'ts-turn-indexed-selection-clock-preserves-or-advances-the-two-words
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-head-arithmetic-slot-env n pins prior)) (after (ts-head-arithmetic-slot-env (1+ n) pins prior))
        (words (ts-rng-current-words before)))
 (implies (and (unsigned-byte-p 10 n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
     (or (not (equal n 1023)) (ts-rng-words-p words)))
    (and (equal (ts-rng-current-words after) (if (equal n 1023) (acl2::ts-advance words) words))
      (equal (ts-rng-configured-words after) (ts-rng-configured-words before))))))
  (equal (getpropc 'ts-turn-the-selection-scan-holds-the-starting-generator-before-commit
                   'acl2::untranslated-theorem nil (w state))
         '(let ((entry (ts-head-arithmetic-slot-env 0 pins prior)) (now (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (<= n 1023) (<= n (len pins))
       (ts-head-clock-uncanceled-window-p pins prior 0) (ts-cdf-clock-contacts-at 0 target entry))
   (and (equal (ts-rng-current-words now) (ts-rng-current-words entry))
        (equal (ts-rng-configured-words now) (ts-rng-configured-words entry))))))
  (equal (getpropc 'ts-turn-the-1024-clock-selection-advances-the-original-generator-exactly-once
                   'acl2::untranslated-theorem nil (w state))
         '(let ((entry (ts-head-arithmetic-slot-env 0 pins prior)) (after (ts-head-arithmetic-slot-env 1024 pins prior)))
  (implies (and (<= 1024 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target entry) (ts-rng-words-p (ts-rng-current-words entry)))
   (and (equal (ts-rng-current-words after) (acl2::ts-advance (ts-rng-current-words entry)))
        (equal (ts-rng-configured-words after) (ts-rng-configured-words entry))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-sample-selection-generator-advance-events-match)
