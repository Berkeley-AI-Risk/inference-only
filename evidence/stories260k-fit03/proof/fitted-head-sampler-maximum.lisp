(in-package "SV")
(include-book "fitted-head-trained-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Clock the fitted maximum register and establish its hold conditions.

(defun ts-head-maximum-if-no-strobe (form)
  (svex-call '?* (list (svex-call '=== (list (ts-sampler-store-score-form) 0)) form 0)))

(defun ts-head-maximum-guarded-next-word ()
  (ts-head-maximum-if-no-strobe (ts-score-path-next-best-form)))

(defun ts-head-maximum-guarded-current-word ()
  (ts-head-maximum-if-no-strobe (ts-score-path-best-form)))

(ts-control-check 0 nil (ts-head-maximum-guarded-next-word) (ts-head-maximum-guarded-current-word)
                  ts-head-maximum-fitted-hold-when-no-score-strobe)

(defthmd ts-head-maximum-no-strobe-selects-the-expression
  (implies (equal (svex-eval (ts-sampler-store-score-form) env) 0)
           (equal (svex-eval (ts-head-maximum-if-no-strobe form) env)
                  (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-head-clock-eval-constant-test
                            (form (ts-sampler-store-score-form)) (n 0))
                 (:instance ts-head-clock-eval-boolean-mux
                            (test (svex-call '=== (list (ts-sampler-store-score-form) 0)))
                            (yes form) (no 0)))
           :in-theory (union-theories '(ts-head-maximum-if-no-strobe
                                        (:e member-equal) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-head-maximum-idle-nonstore-retains-the-current-word
  (let ((env (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 0 nil env)
                  (equal (svex-eval (ts-sampler-store-score-form) env) 0))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (svex-eval (ts-score-path-best-form) env))))
  :hints (("Goal"
           :use (ts-score-path-maximum-state-at-the-next-edge
                 (:instance ts-head-maximum-fitted-hold-when-no-score-strobe
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-maximum-no-strobe-selects-the-expression
                            (env (ts-row-edge-env rst rx prior)) (form (ts-score-path-best-form)))
                 (:instance ts-head-maximum-no-strobe-selects-the-expression
                            (env (ts-row-edge-env rst rx prior)) (form (ts-score-path-next-best-form))))
           :in-theory (union-theories '(ts-head-maximum-guarded-next-word ts-head-maximum-guarded-current-word)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-terminal-contacts-qualify-the-score-slot
  (implies (and (ts-head-clock-live-mac-p env)
                (equal (svex-eval (ts-head-clock-field :age) env) 7)
                (equal (svex-eval (ts-head-clock-field :column) env) 63))
           (ts-head-score-slot-p env))
  :hints (("Goal"
           :use (ts-head-logit-final-column-qualifies-score-slot
                 (:instance ts-head-logit-terminal-column-selects-score-form
                            (form (ts-head-score-slot-form)))
                 (:instance ts-head-logit-terminal-column-selects-score-form
                            (form *ts-head-score-slot-value*)))
           :in-theory (union-theories '(ts-head-score-slot-p ts-head-logit-score-slot-form
                                        ts-head-logit-reference-score-slot-form ts-row-eval-of-integer
                                        (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(ts-control-check 2 nil (ts-score-path-next-best-form) (ts-score-path-best-form)
                  ts-head-maximum-gap-holds-maximum)
(ts-control-check 3 nil (ts-score-path-next-best-form) (ts-score-path-best-form)
                  ts-head-maximum-lookup-holds-maximum)
(ts-control-check 4 nil (ts-score-path-next-best-form) (ts-score-path-best-form)
                  ts-head-maximum-sum-holds-maximum)

; The sampler enters READ_SCORE at the last vocabulary-head clock.

(fgl::def-fgl-thm ts-head-maximum-indexed-clock-arithmetic
  (implies (unsigned-byte-p 18 n)
           (let ((row (logtail 9 n)) (last (equal (loghead 9 n) 511)))
             (and (unsigned-byte-p 9 row)
                  (equal last (and (equal (loghead 3 n) 7)
                                   (equal (loghead 6 (logtail 3 n)) 63)))
                  (equal (and last (equal row 511)) (equal n 262143))
                  (implies last (equal (+ (* 512 row) 511) n))
                  (equal (logtail 9 (1+ n)) (if last (1+ row) row)))))
  :rule-classes nil)

(defthmd ts-head-maximum-indexed-head-clock-is-live
  (let ((env (ts-head-arithmetic-slot-env n pins prior))
        (first (ts-head-arithmetic-slot-env 0 pins prior))
        (sample (nth n pins)))
    (implies (and (natp n) (< n (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) 0)
                  (ts-head-clock-uncanceled-window-p pins prior 0))
             (and (unsigned-byte-p 18 n)
                  (bitp (car sample)) (bitp (cadr sample))
                  (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-control-cancel-form) env) 0)
                  (equal (ts-head-clock-position env) n))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-indexed-edge-follows-the-live-prefix (pos 0))
                 (:instance ts-head-logit-nth-edge-of-window-is-qualified (pos 0))
                 ts-head-logit-slot-state-replays-the-taken-prefix)
           :in-theory (union-theories '(ts-head-arithmetic-slot-env unsigned-byte-p integer-range-p natp
                                        fix-of-number unicity-of-0 (:e natp) (:e integerp) (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-next-phase-at-indexed-head-clock
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior))
        (current (ts-head-arithmetic-slot-env n pins prior))
        (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (natp n) (< n (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) 0)
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (equal (svex-eval (ts-control-phase-form) current) 0))
             (equal (svex-eval (ts-control-phase-form) after)
                    (if (equal n 262143) 1 0))))
  :hints (("Goal"
           :use (ts-head-maximum-indexed-head-clock-is-live
                 ts-head-logit-slot-state-is-advanced-by-one-sample
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins prior)))
                 ts-head-maximum-indexed-clock-arithmetic
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env n pins prior)))
                 (:instance ts-head-clock-terminal-mac-starts-the-fitted-sampler
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-control-live-phase-p
                                        (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-sampler-is-idle-until-the-last-head-edge
  (let ((first (ts-head-arithmetic-slot-env 0 pins prior))
        (after (ts-head-arithmetic-slot-env n pins prior)))
    (implies (and (natp n) (<= n 262144) (<= n (len pins))
                  (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) 0)
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (equal (svex-eval (ts-control-phase-form) first) 0))
             (equal (svex-eval (ts-control-phase-form) after)
                    (if (equal n 262144) 1 0))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) zp natp
                                        (:e natp) (:e integerp) (:e zp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-maximum-next-phase-at-indexed-head-clock (n (1- n))))
           :in-theory (union-theories '(zp natp fix-of-number unicity-of-0 acl2::fold-consts-in-+ commutativity-of-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

; Recover the trained sum at the physical MAC contact on each score strobe.

(defthmd ts-head-maximum-defined-row-mac-is-the-integer-dot
  (let* ((issue-pins (nthcdr 2 pins))
         (issue-state (ts-head-arithmetic-slot-state 2 pins prior))
         (store (ts-head-arithmetic-slot-env 511 pins prior))
         (sum (ts-head-logit-integer-dot 64 issue-pins issue-state)))
    (implies (and (<= 512 (len pins))
                  (ts-head-logit-live-columns-p 64 issue-pins issue-state)
                  (equal (ts-head-logit-captured-accumulator issue-pins issue-state) 0))
             (equal (svex-eval (ts-head-score-mac-form) store)
                    (loghead 40 sum))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-defined-final-mac-is-the-stored-word-at-clock-511 (acc 0))
                 (:instance ts-head-logit-column-recurrence
                            (n 64) (pins (nthcdr 2 pins))
                            (prior (ts-head-arithmetic-slot-state 2 pins prior)) (acc 0))
                 (:instance ts-head-logit-expected-dot-truncates-only-the-final-sum
                            (n 64) (pins (nthcdr 2 pins))
                            (prior (ts-head-arithmetic-slot-state 2 pins prior)) (acc 0)))
           :in-theory (union-theories '(fix-of-number unicity-of-0 (:type-prescription ts-head-logit-integer-dot)
                                        (:e unsigned-byte-p) (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund ts-head-maximum-qualified-scan-p (clears pins frame)
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior)))
    (and (equal (len clears) 4096)
         (ts-head-entry-clear-at-position-p (ts-row-edge-env (caar clears) (cadar clears) frame) 0)
         (ts-head-entry-live-clear-window-p clears frame 0)
         (ts-head-logit-defined-activation-frame-p frame)
         (equal (svex-eval (ts-control-cancel-form) first) 0)
         (<= 262144 (len pins))
         (ts-head-clock-uncanceled-window-p pins prior 0))))

(defthmd ts-head-maximum-qualified-scan-starts-at-the-first-mac
  (let ((first (ts-head-arithmetic-slot-env 0 pins (ts-row-replay clears frame))))
    (implies (ts-head-maximum-qualified-scan-p clears pins frame)
             (and (ts-head-clock-live-mac-p first)
                  (equal (ts-head-clock-position first) 0))))
  :hints (("Goal"
           :use ((:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clears) (prior frame) (pos 0)
                            (next-rst (caar pins)) (next-rx (cadar pins))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-head-logit-zero-clock-slot-state ts-head-logit-nth-zero-is-car
                                        fix-of-number unicity-of-0 (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-cleared-scan-drives-each-trained-mac-word
  (let* ((prior (ts-row-replay clears frame))
         (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame) (unsigned-byte-p 9 row))
             (equal (svex-eval (ts-head-score-mac-form) store)
                    (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))))
  :hints (("Goal"
           :use (ts-head-logit-row-offset-fits-the-head-window
                 ts-head-logit-cleared-head-scan-qualifies-any-scheduled-row
                 ts-head-logit-cleared-head-window-derives-each-trained-dot
                 (:instance ts-head-logit-uncanceled-suffix-starts-at-the-advanced-clock
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-slot-state-replays-the-taken-prefix
                            (n (* 512 row)) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-take-window-keeps-qualification
                            (n (* 512 row)) (prior (ts-row-replay clears frame)) (pos 0))
                 (:instance ts-head-logit-slot-env-splits-at-a-clock
                            (left (* 512 row)) (right 511) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-row-window-enters-with-the-cleared-accumulator
                            (earlier-mac (take (* 512 row) pins)) (pins (nthcdr (* 512 row) pins)))
                 (:instance ts-head-maximum-defined-row-mac-is-the-integer-dot
                            (pins (nthcdr (* 512 row) pins))
                            (prior (ts-head-arithmetic-slot-state (* 512 row) pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-logit-scheduled-row-window-p ts-head-maximum-qualified-scan-p
                                        acl2::len-of-take acl2::nfix-when-natp
                                        (:e posp) (:e natp) (:e integerp) (:e nfix)
                                        fix-of-number unicity-of-0 commutativity-of-+ natp
                                        (:e binary-*) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

; Relate the scheduled hardware steps to a signed maximum over rows.

(defun ts-head-maximum-pick-word (row old word)
  (if (or (equal row 0) (< (logext 40 old) (logext 40 word))) word old))

(defun ts-head-maximum-model-rows (rows frame initial)
  (if (zp rows) initial
    (let* ((row (1- rows))
           (word (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))
           (old (ts-head-maximum-model-rows row frame initial)))
      (ts-head-maximum-pick-word row old word))))

(defthmd ts-head-maximum-model-rows-step
  (implies (natp row)
           (equal (ts-head-maximum-model-rows (1+ row) frame initial)
                  (ts-head-maximum-pick-word row (ts-head-maximum-model-rows row frame initial)
                    (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame)))))
  :hints (("Goal" :expand ((ts-head-maximum-model-rows (1+ row) frame initial))
           :in-theory (e/d (natp) (ts-head-maximum-pick-word ts-head-logit-model-row-dot loghead)))))

(defthmd ts-head-maximum-model-is-defined-after-row-zero
  (implies (posp rows)
           (unsigned-byte-p 40 (ts-head-maximum-model-rows rows frame initial)))
  :hints (("Goal" :induct (ts-head-maximum-model-rows rows frame initial)
           :in-theory (e/d (ts-head-maximum-pick-word bitops::unsigned-byte-p-of-loghead)
                           (ts-head-logit-model-row-dot loghead logext (tau-system))))))

(defthmd ts-head-maximum-scheduled-nonstore-holds-the-word
  (let* ((prior (ts-row-replay clears frame))
         (current (ts-head-arithmetic-slot-env n pins prior))
         (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (natp n) (< n 262144)
                  (not (equal (loghead 9 n) 511))
                  (equal (svex-eval (ts-control-phase-form) current) 0))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (svex-eval (ts-score-path-best-form) current))))
  :hints (("Goal"
           :use (ts-head-maximum-qualified-scan-starts-at-the-first-mac
                 (:instance ts-head-maximum-indexed-head-clock-is-live (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame))))
                 (:instance ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (prior (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-idle-nonstore-retains-the-current-word
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-scheduled-store-updates-the-word
  (let* ((prior (ts-row-replay clears frame))
         (current (ts-head-arithmetic-slot-env n pins prior))
         (after (ts-head-arithmetic-slot-env (1+ n) pins prior))
         (row (logtail 9 n))
         (old (svex-eval (ts-score-path-best-form) current))
         (word (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (natp n) (< n 262144) (equal (loghead 9 n) 511)
                  (equal (svex-eval (ts-control-phase-form) current) 0)
                  (or (equal row 0) (unsigned-byte-p 40 old)))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (ts-head-maximum-pick-word row old word))))
  :hints (("Goal"
           :use (ts-head-maximum-qualified-scan-starts-at-the-first-mac
                 ts-head-maximum-indexed-clock-arithmetic
                 (:instance ts-head-maximum-indexed-head-clock-is-live (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor
                            (env (ts-head-arithmetic-slot-env n pins (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-terminal-contacts-qualify-the-score-slot
                            (env (ts-head-arithmetic-slot-env n pins (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-cleared-scan-drives-each-trained-mac-word (row (logtail 9 n)))
                 (:instance ts-head-score-slot-updates-the-retained-signed-maximum
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame)))
                            (index (logtail 9 n))
                            (mac (loghead 40 (ts-head-logit-model-row-dot 64 (logtail 9 n) 0 frame)))
                            (best (svex-eval (ts-score-path-best-form)
                                            (ts-head-arithmetic-slot-env n pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p ts-head-clock-field ts-head-maximum-pick-word
                                        bitops::unsigned-byte-p-of-loghead
                                        (:e <) (:e integerp) (:e nfix) (:e loghead) (:e logtail)
                                        (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Induct over all completed head clocks, including non-store clocks.

(defthmd ts-head-maximum-model-prefix-follows-one-scheduled-clock
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (current (ts-head-arithmetic-slot-env n pins prior))
         (after (ts-head-arithmetic-slot-env (1+ n) pins prior))
         (initial (svex-eval (ts-score-path-best-form) first)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (natp n) (< n 262144)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (equal (svex-eval (ts-score-path-best-form) current)
                         (ts-head-maximum-model-rows (logtail 9 n) frame initial)))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (ts-head-maximum-model-rows (logtail 9 (1+ n)) frame initial))))
  :hints (("Goal"
           :cases ((equal (loghead 9 n) 511))
           :use (ts-head-maximum-qualified-scan-starts-at-the-first-mac
                 ts-head-maximum-indexed-clock-arithmetic
                 ts-head-maximum-scheduled-nonstore-holds-the-word
                 ts-head-maximum-scheduled-store-updates-the-word
                 (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-maximum-model-rows-step
                            (row (logtail 9 n))
                            (initial (svex-eval (ts-score-path-best-form)
                                                (ts-head-arithmetic-slot-env 0 pins (ts-row-replay clears frame)))))
                 (:instance ts-head-maximum-model-is-defined-after-row-zero
                            (rows (logtail 9 n))
                            (initial (svex-eval (ts-score-path-best-form)
                                                (ts-head-arithmetic-slot-env 0 pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p unsigned-byte-p integer-range-p
                                        natp posp (:e <) (:e expt) (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-maximum-model-prefix-matches-the-fitted-register
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (after (ts-head-arithmetic-slot-env n pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (natp n) (<= n 262144)
                  (equal (svex-eval (ts-control-phase-form) first) 0))
             (equal (svex-eval (ts-score-path-best-form) after)
                    (ts-head-maximum-model-rows (logtail 9 n) frame
                      (svex-eval (ts-score-path-best-form) first)))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins (ts-row-replay clears frame))
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state)
                                        natp zp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-head-maximum-model-prefix-follows-one-scheduled-clock (n (1- n))))
           :in-theory (union-theories '(zp natp fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((ts-head-maximum-model-rows 0 frame
                     (svex-eval (ts-score-path-best-form)
                                (ts-head-arithmetic-slot-env 0 pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <) (:e logtail))
                                      (theory 'minimal-theory)))))

(defthmd ts-head-maximum-model-rows-overwrite-the-initial-word
  (implies (posp rows)
           (equal (ts-head-maximum-model-rows rows frame initial)
                  (ts-head-maximum-model-rows rows frame 0)))
  :hints (("Goal" :induct (ts-head-maximum-model-rows rows frame initial)
           :in-theory (e/d (ts-head-maximum-pick-word)
                           (ts-head-logit-model-row-dot loghead logext (tau-system))))))

(defthmd ts-head-maximum-first-sampler-read-has-the-completed-model-maximum
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 pins prior))
         (after (ts-head-arithmetic-slot-env 262144 pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0))
             (and (equal (svex-eval (ts-control-phase-form) after) 1)
                  (equal (svex-eval (ts-score-path-best-form) after)
                         (ts-head-maximum-model-rows 512 frame 0)))))
  :hints (("Goal"
           :use (ts-head-maximum-qualified-scan-starts-at-the-first-mac
                 (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge
                            (n 262144) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-maximum-model-prefix-matches-the-fitted-register (n 262144))
                 (:instance ts-head-maximum-model-rows-overwrite-the-initial-word
                            (rows 512)
                            (initial (svex-eval (ts-score-path-best-form)
                                                (ts-head-arithmetic-slot-env 0 pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p
                                        (:e natp) (:e posp) (:e logtail) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
