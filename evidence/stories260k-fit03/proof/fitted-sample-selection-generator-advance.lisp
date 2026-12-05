; Hold the fitted generator through selection, then advance the original word pair on the final crossing.
(in-package "SV")
(include-book "fitted-reset-history-to-trained-sampled-token" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(ts-control-check 5 t (ts-row-pre-contact-term "reset_n") 1 ts-turn-5-reset-released)
(ts-control-check 5 t (ts-row-pre-contact-term "seed_write") 0 ts-turn-5-seed-held)
(ts-control-check 5 t (ts-cdf-commit-form) 0 ts-turn-5-no-commit)
(ts-control-check 6 t (ts-row-pre-contact-term "reset_n") 1 ts-turn-6-reset-released)
(ts-control-check 6 t (ts-row-pre-contact-term "seed_write") 0 ts-turn-6-seed-held)
(ts-control-check 6 t (ts-cdf-commit-form) 0 ts-turn-6-no-commit)
(ts-control-check 7 t (ts-row-pre-contact-term "reset_n") 1 ts-turn-7-reset-released)
(ts-control-check 7 t (ts-row-pre-contact-term "seed_write") 0 ts-turn-7-seed-held)
(ts-control-check 7 t (ts-cdf-commit-form) 0 ts-turn-7-no-commit)
(ts-control-check 8 t (ts-row-pre-contact-term "reset_n") 1 ts-turn-8-reset-released)
(ts-control-check 8 t (ts-row-pre-contact-term "seed_write") 0 ts-turn-8-seed-held)
(ts-control-check 8 t (ts-cdf-commit-form) 0 ts-turn-8-no-commit)
(ts-control-check 9 t (ts-row-pre-contact-term "reset_n") 1 ts-turn-9-reset-released)
(ts-control-check 9 t (ts-row-pre-contact-term "seed_write") 0 ts-turn-9-seed-held)

(defthmd ts-turn-the-generator-controls-during-a-live-sample
 (let ((row (svex-eval (ts-sampler-current-row-form) env)))
  (implies (and (member-equal phase '(5 6 7 8 9)) (ts-control-live-phase-p phase t env)
                (or (not (equal phase 9)) (unsigned-byte-p 9 row)))
   (ts-rng-pattern-matches-p (ts-rng-branch-pattern
         (if (and (equal phase 9) (equal row 511)) :commit :hold)) (ts-rng-gate-fields) env)))
 :hints (("Goal" :cases ((equal phase 5) (equal phase 6) (equal phase 7) (equal phase 8) (equal phase 9))
     :use (ts-turn-5-reset-released ts-turn-5-seed-held ts-turn-5-no-commit
            ts-turn-6-reset-released ts-turn-6-seed-held ts-turn-6-no-commit
            ts-turn-7-reset-released ts-turn-7-seed-held ts-turn-7-no-commit
            ts-turn-8-reset-released ts-turn-8-seed-held ts-turn-8-no-commit
            ts-turn-9-reset-released ts-turn-9-seed-held
            ts-cdf-commit-is-one-exactly-on-row-511)
     :in-theory (union-theories '(ts-rng-pattern-matches-p ts-rng-gate-fields ts-rng-branch-pattern
          ts-control-live-phase-p ts-row-eval-of-integer member-equal car-cons cdr-cons endp (:e endp) (:e bitp)
          (:e equal) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross
 (let* ((env (ts-row-edge-env rst rx prior)) (words (ts-rng-current-words env))
        (row (svex-eval (ts-sampler-current-row-form) env))
        (last (and (equal phase 9) (equal row 511)))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (member-equal phase '(5 6 7 8 9)) (ts-control-live-phase-p phase t env)
          (or (not (equal phase 9)) (unsigned-byte-p 9 row)) (or (not last) (ts-rng-words-p words)))
   (and (equal (ts-rng-configured-words after) (ts-rng-configured-words env))
        (equal (ts-rng-current-words after) (if last (acl2::ts-advance words) words)))))
 :hints (("Goal" :use ((:instance ts-turn-the-generator-controls-during-a-live-sample (env (ts-row-edge-env rst rx prior)))
     (:instance ts-rng-commit-edge-computes-both-pairs (env (ts-row-edge-env rst rx prior)))
     (:instance ts-rng-hold-edge-computes-both-pairs (env (ts-row-edge-env rst rx prior)))
     ts-rng-post-clock-words-are-the-four-physical-next-values)
  :in-theory (union-theories '(ts-rng-generator-after ts-rng-configuration-after car-cons cdr-cons
          (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-turn-index-1023-is-the-only-final-cross
 (implies (unsigned-byte-p 10 n)
   (and (member-equal (ts-cdf-clock-phase-at n) '(5 6 7 8 9))
        (equal (and (equal (ts-cdf-clock-phase-at n) 9) (equal (ts-cdf-clock-row-at n) 511)) (equal n 1023))))
 :rule-classes nil)
(defthmd ts-turn-indexed-selection-clock-preserves-or-advances-the-two-words
 (let* ((before (ts-head-arithmetic-slot-env n pins prior)) (after (ts-head-arithmetic-slot-env (1+ n) pins prior))
        (words (ts-rng-current-words before)))
 (implies (and (unsigned-byte-p 10 n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
     (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
     (or (not (equal n 1023)) (ts-rng-words-p words)))
    (and (equal (ts-rng-current-words after) (if (equal n 1023) (acl2::ts-advance words) words))
      (equal (ts-rng-configured-words after) (ts-rng-configured-words before)))))
 :hints (("Goal" :use (ts-turn-index-1023-is-the-only-final-cross ts-cdf-clock-timeline-arithmetic
      ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target ts-mass-scan-indexed-edge-has-live-pins
      ts-head-logit-slot-state-is-advanced-by-one-sample
      (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins)) (prior (ts-head-arithmetic-slot-state n pins prior)))
      (:instance ts-turn-a-live-sampler-clock-holds-the-generator-until-the-final-cross
         (phase (ts-cdf-clock-phase-at n)) (rst (car (nth n pins))) (rx (cadr (nth n pins)))
         (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins))) (prior (ts-head-arithmetic-slot-state n pins prior))))
     :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-head-arithmetic-slot-env ts-control-live-phase-p
        unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e natp) (:e integerp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-turn-the-selection-scan-holds-the-starting-generator-before-commit
 (let ((entry (ts-head-arithmetic-slot-env 0 pins prior)) (now (ts-head-arithmetic-slot-env n pins prior)))
  (implies (and (natp n) (<= n 1023) (<= n (len pins))
       (ts-head-clock-uncanceled-window-p pins prior 0) (ts-cdf-clock-contacts-at 0 target entry))
   (and (equal (ts-rng-current-words now) (ts-rng-current-words entry))
        (equal (ts-rng-configured-words now) (ts-rng-configured-words entry)))))
 :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
      :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp (:e natp) (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory))
      :do-not '(preprocess generalize eliminate-destructors))
     ("Subgoal *1/2" :use ((:instance ts-turn-indexed-selection-clock-preserves-or-advances-the-two-words (n (1- n))))
      :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number unicity-of-0 acl2::fold-consts-in-+
        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt)) (theory 'minimal-theory)))
     ("Subgoal *1/1" :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory)))))
(defthmd ts-turn-the-1024-clock-selection-advances-the-original-generator-exactly-once
 (let ((entry (ts-head-arithmetic-slot-env 0 pins prior)) (after (ts-head-arithmetic-slot-env 1024 pins prior)))
  (implies (and (<= 1024 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0)
       (ts-cdf-clock-contacts-at 0 target entry) (ts-rng-words-p (ts-rng-current-words entry)))
   (and (equal (ts-rng-current-words after) (acl2::ts-advance (ts-rng-current-words entry)))
        (equal (ts-rng-configured-words after) (ts-rng-configured-words entry)))))
 :hints (("Goal" :use ((:instance ts-turn-the-selection-scan-holds-the-starting-generator-before-commit (n 1023))
    (:instance ts-turn-indexed-selection-clock-preserves-or-advances-the-two-words (n 1023)))
    :in-theory (union-theories '((:e binary-+) (:e unsigned-byte-p) (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
