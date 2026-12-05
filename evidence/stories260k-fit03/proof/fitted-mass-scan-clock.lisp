(in-package "SV")
(include-book "fitted-head-reference-maximum"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the fitted SUM advance and the last head score's row initialization.

(defun ts-mass-scan-sum-reference-phase ()
  (svex-call '?* (list (svex-call '=== (list (ts-sampler-current-row-form) 511)) 5 1)))

(defun ts-mass-scan-sum-reference-row ()
  (ts-head-clock-increment 9 (ts-sampler-current-row-form)))

(defun ts-mass-scan-when-row-defined (form)
  (svex-call '?* (list (ts-head-clock-sized 9 (ts-sampler-current-row-form)) form 0)))

(defun ts-mass-scan-guarded-sum-next-phase ()
  (ts-mass-scan-when-row-defined (ts-control-next-phase-form)))

(defun ts-mass-scan-guarded-sum-reference-phase ()
  (ts-mass-scan-when-row-defined (ts-mass-scan-sum-reference-phase)))

(defun ts-mass-scan-guarded-sum-next-row ()
  (ts-mass-scan-when-row-defined (ts-control-next-row-form)))

(defun ts-mass-scan-guarded-sum-reference-row ()
  (ts-mass-scan-when-row-defined (ts-mass-scan-sum-reference-row)))

(ts-control-check 4 t (ts-mass-scan-guarded-sum-next-phase) (ts-mass-scan-guarded-sum-reference-phase)
                  ts-mass-scan-sum-advances-to-next-read-or-draw)

(ts-control-check 4 t (ts-mass-scan-guarded-sum-next-row) (ts-mass-scan-guarded-sum-reference-row)
                  ts-mass-scan-sum-increments-row)

(ts-control-check 3 t (ts-row-fitted-state-form "core_busy") 0
                  ts-mass-scan-live-lookup-keeps-the-core-idle)

(ts-control-check 4 t (ts-row-fitted-state-form "core_busy") 0
                  ts-mass-scan-live-sum-keeps-the-core-idle)

(defun ts-mass-scan-final-score-test ()
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-sampler-store-score-form) 1))
                   (svex-call '=== (list (ts-head-score-index-form) 511)))))

(defun ts-mass-scan-row-at-final-score ()
  (svex-call '?* (list (ts-mass-scan-final-score-test) (ts-control-next-row-form) 0)))

(ts-control-check 0 nil (ts-mass-scan-row-at-final-score) 0
                  ts-mass-scan-final-head-edge-sets-row-zero)

; Bind each live phase to the next fitted phase, row, and retained maximum.

(defthmd ts-mass-scan-row-defined-selects-the-term
  (implies (unsigned-byte-p 9 (svex-eval (ts-sampler-current-row-form) env))
           (equal (svex-eval (ts-mass-scan-when-row-defined form) env) (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 9) (form (ts-sampler-current-row-form)))
                 (:instance ts-head-clock-eval-constant-test
                            (form (s14-public-unsigned-check 9 (ts-sampler-current-row-form))) (n -1))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (ts-head-clock-sized 9 (ts-sampler-current-row-form)))))
           :in-theory (union-theories '(ts-mass-scan-when-row-defined ts-head-clock-sized
                                        (:e natp) (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-sum-computes-the-next-phase-and-row
  (let ((row (svex-eval (ts-sampler-current-row-form) env)))
    (implies (and (ts-control-live-phase-p 4 t env) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-next-phase-form) env) (if (equal row 511) 5 1))
                  (equal (svex-eval (ts-control-next-row-form) env) (loghead 9 (1+ row))))))
  :hints (("Goal"
           :use (ts-mass-scan-sum-advances-to-next-read-or-draw
                 ts-mass-scan-sum-increments-row
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-control-next-phase-form)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-control-next-row-form)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-mass-scan-sum-reference-phase)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-mass-scan-sum-reference-row)))
                 (:instance ts-head-clock-eval-constant-test (form (ts-sampler-current-row-form)) (n 511))
                 (:instance ts-head-clock-eval-boolean-mux
                            (test (svex-call '=== (list (ts-sampler-current-row-form) 511))) (yes 5) (no 1))
                 (:instance ts-head-clock-eval-width-increment (width 9) (form (ts-sampler-current-row-form))))
           :in-theory (union-theories '(ts-mass-scan-guarded-sum-next-phase ts-mass-scan-guarded-sum-next-row
                                        ts-mass-scan-guarded-sum-reference-phase ts-mass-scan-guarded-sum-reference-row
                                        ts-mass-scan-sum-reference-phase ts-mass-scan-sum-reference-row
                                        ts-row-eval-of-integer unsigned-byte-p integer-range-p
                                        (:e member-equal) (:e natp) (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-controller-steps-and-keeps-the-maximum
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (row (svex-eval (ts-sampler-current-row-form) before)))
    (implies (and (bitp rst) (bitp rx) (member-equal phase '(1 2 3 4))
                  (ts-control-live-phase-p phase t before) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-phase-form) after)
                         (if (equal phase 4) (if (equal row 511) 5 1) (1+ phase)))
                  (equal (svex-eval (ts-sampler-current-row-form) after)
                         (if (equal phase 4) (loghead 9 (1+ row)) row))
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-score-path-best-form) after)
                         (svex-eval (ts-score-path-best-form) before)))))
  :hints (("Goal"
           :cases ((equal phase 1) (equal phase 2) (equal phase 3) (equal phase 4))
           :use (ts-control-next-phase-is-observed-at-the-next-clock
                 ts-control-next-row-is-observed-at-the-next-clock
                 ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-score-path-maximum-state-at-the-next-edge
                 (:instance ts-mass-scan-sum-computes-the-next-phase-and-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-score-read-advances-to-gap (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-gap-advances-to-lookup (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-lookup-advances-to-sum (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-score-read-preserves-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-gap-preserves-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-lookup-preserves-the-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-score-read-keeps-idle-core (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-gap-keeps-idle-core (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-live-lookup-keeps-the-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-live-sum-keeps-the-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-score-path-score-read-preserves-the-maximum (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-maximum-gap-holds-maximum (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-maximum-lookup-holds-maximum (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-head-maximum-sum-holds-maximum (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-control-live-phase-p ts-row-eval-of-integer member-equal (:e member-equal)
                                        (:e integerp) car-cons cdr-cons (:e 4vec-concat) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Check both physical write ports independently of the data payload.

(defun ts-mass-scan-low-write-enable ()
  (ts-row-port-enable-form 0 t))

(defun ts-mass-scan-high-write-enable ()
  (ts-row-port-enable-form 1 t))

(defun ts-mass-scan-low-write-base ()
  (ts-row-port-base-form 0 t))

(defun ts-mass-scan-high-write-base ()
  (ts-row-port-base-form 1 t))

(ts-control-check 1 t (ts-mass-scan-low-write-enable) 0 ts-mass-scan-score-read-keeps-low-bank)
(ts-control-check 1 t (ts-mass-scan-high-write-enable) 0 ts-mass-scan-score-read-keeps-high-bank)
(ts-control-check 2 t (ts-mass-scan-low-write-enable) 0 ts-mass-scan-gap-keeps-low-bank)
(ts-control-check 2 t (ts-mass-scan-high-write-enable) 0 ts-mass-scan-gap-keeps-high-bank)
(ts-control-check 3 t (ts-mass-scan-low-write-enable) 0 ts-mass-scan-lookup-keeps-low-bank)
(ts-control-check 3 t (ts-mass-scan-high-write-enable) 0 ts-mass-scan-lookup-keeps-high-bank)
(ts-control-check 4 t (ts-mass-scan-low-write-enable) 1 ts-mass-scan-sum-writes-low-bank)
(ts-control-check 4 t (ts-mass-scan-high-write-enable) 1 ts-mass-scan-sum-writes-high-bank)

(defun ts-mass-scan-guarded-low-write-base ()
  (ts-mass-scan-when-row-defined (ts-mass-scan-low-write-base)))

(defun ts-mass-scan-guarded-high-write-base ()
  (ts-mass-scan-when-row-defined (ts-mass-scan-high-write-base)))

(defun ts-mass-scan-guarded-reference-write-base ()
  (ts-mass-scan-when-row-defined (ts-sampler-mass-write-base)))

(ts-control-check 4 t (ts-mass-scan-guarded-low-write-base) (ts-mass-scan-guarded-reference-write-base)
                  ts-mass-scan-sum-addresses-low-bank)
(ts-control-check 4 t (ts-mass-scan-guarded-high-write-base) (ts-mass-scan-guarded-reference-write-base)
                  ts-mass-scan-sum-addresses-high-bank)

(defthmd ts-mass-scan-ports-only-write-the-current-row-at-sum
  (let ((row (svex-eval (ts-sampler-current-row-form) env)))
    (implies (and (member-equal phase '(1 2 3 4)) (ts-control-live-phase-p phase t env)
                  (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-row-port-enable-form plane t) env) (if (equal phase 4) 1 0))
                  (implies (equal phase 4)
                           (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))))))
  :hints (("Goal"
           :cases ((equal plane 0) (equal phase 1) (equal phase 2) (equal phase 3) (equal phase 4))
           :use (ts-mass-scan-score-read-keeps-low-bank ts-mass-scan-score-read-keeps-high-bank
                 ts-mass-scan-gap-keeps-low-bank ts-mass-scan-gap-keeps-high-bank
                 ts-mass-scan-lookup-keeps-low-bank ts-mass-scan-lookup-keeps-high-bank
                 ts-mass-scan-sum-writes-low-bank ts-mass-scan-sum-writes-high-bank
                 ts-mass-scan-sum-addresses-low-bank ts-mass-scan-sum-addresses-high-bank
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-mass-scan-low-write-base)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-mass-scan-high-write-base)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-sampler-mass-write-base)))
                 (:instance ts-sampler-row-base-form-is-the-numerical-address
                            (row (svex-eval (ts-sampler-current-row-form) env))))
           :in-theory (union-theories '(ts-mass-scan-low-write-enable ts-mass-scan-high-write-enable
                                        ts-mass-scan-low-write-base ts-mass-scan-high-write-base
                                        ts-mass-scan-guarded-low-write-base ts-mass-scan-guarded-high-write-base
                                        ts-mass-scan-guarded-reference-write-base ts-row-eval-of-integer
                                        (:e integerp) member-equal
                                        car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Prove the mass-read entry and index every edge of the fixed scan.

(defthmd ts-mass-scan-final-score-drives-next-row-zero
  (implies (and (ts-control-live-phase-p 0 nil env)
                (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                (equal (svex-eval (ts-head-score-index-form) env) 511))
           (equal (svex-eval (ts-control-next-row-form) env) 0))
  :hints (("Goal"
           :use (ts-mass-scan-final-head-edge-sets-row-zero
                 (:instance ts-head-clock-eval-constant-test (form (ts-sampler-store-score-form)) (n 1))
                 (:instance ts-head-clock-eval-constant-test (form (ts-head-score-index-form)) (n 511))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (ts-mass-scan-final-score-test)) (form (ts-control-next-row-form))))
           :in-theory (union-theories '(ts-mass-scan-final-score-test ts-mass-scan-row-at-final-score
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer
                                        (:e member-equal) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-head-terminal-initializes-the-mass-row
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                  (equal (ts-head-clock-position before) 262143)
                  (ts-control-live-phase-p 0 nil before))
             (and (equal (svex-eval (ts-sampler-current-row-form) after) 0)
                  (equal (svex-eval (ts-control-core-busy-form) after) 0))))
  :hints (("Goal"
           :use (ts-control-next-row-is-observed-at-the-next-clock
                 ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor (field :busy))
                 (:instance ts-head-logit-live-position-decodes-the-physical-cursor (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-final-score-drives-next-row-zero (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-head-clock-model-next ts-head-clock-field
                                        (:e member-equal) (:e integerp) (:e loghead) (:e logtail) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Derive the port and state schedule from one uncanceled scan history.

(defun ts-mass-scan-phase-at (n)
  (if (equal n 2048) 5 (1+ (loghead 2 n))))

(defun ts-mass-scan-row-at (n)
  (loghead 9 (logtail 2 n)))

(fgl::def-fgl-thm ts-mass-scan-timeline-arithmetic
  (implies (unsigned-byte-p 11 n)
           (let ((phase (ts-mass-scan-phase-at n))
                 (row (ts-mass-scan-row-at n)))
             (and (member-equal phase '(1 2 3 4)) (unsigned-byte-p 9 row)
                  (equal (ts-mass-scan-phase-at (1+ n))
                         (if (equal phase 4) (if (equal row 511) 5 1) (1+ phase)))
                  (equal (ts-mass-scan-row-at (1+ n))
                         (if (equal phase 4) (loghead 9 (1+ row)) row)))))
  :rule-classes nil)

(defund ts-mass-scan-contacts-at (n best env)
  (and (equal (svex-eval (ts-control-phase-form) env) (ts-mass-scan-phase-at n))
       (equal (svex-eval (ts-sampler-current-row-form) env) (ts-mass-scan-row-at n))
       (equal (svex-eval (ts-control-core-busy-form) env) 0)
       (equal (svex-eval (ts-score-path-best-form) env) best)))

(defthmd ts-mass-scan-indexed-edge-has-live-pins
  (let ((env (ts-head-arithmetic-slot-env n pins prior))
        (sample (nth n pins)))
    (implies (and (natp n) (< n (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0))
             (and (bitp (car sample)) (bitp (cadr sample))
                  (equal (svex-eval (ts-control-cancel-form) env) 0))))
  :hints (("Goal"
           :use ((:instance ts-head-logit-nth-edge-of-window-is-qualified (pos 0))
                 ts-head-logit-slot-state-replays-the-taken-prefix)
           :in-theory (union-theories '(ts-head-arithmetic-slot-env fix-of-number unicity-of-0
                                        natp (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-indexed-timeline-advances-one-edge
  (let ((before (ts-head-arithmetic-slot-env n pins prior))
        (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (unsigned-byte-p 11 n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at n best before))
             (ts-mass-scan-contacts-at (1+ n) best after)))
  :hints (("Goal"
           :use (ts-mass-scan-timeline-arithmetic ts-mass-scan-indexed-edge-has-live-pins
                 ts-head-logit-slot-state-is-advanced-by-one-sample
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins prior)))
                 (:instance ts-mass-scan-controller-steps-and-keeps-the-maximum
                            (phase (ts-mass-scan-phase-at n))
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
  (implies (and (natp n) (<= n 2048) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior 0)
                (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior)))
           (ts-mass-scan-contacts-at n best (ts-head-arithmetic-slot-env n pins prior)))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-mass-scan-indexed-timeline-advances-one-edge (n (1- n))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-physical-ports-follow-the-scheduled-row
  (let* ((env (ts-head-arithmetic-slot-env n pins prior))
         (phase (ts-mass-scan-phase-at n))
         (row (ts-mass-scan-row-at n)))
    (implies (and (unsigned-byte-p 11 n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-mass-scan-contacts-at 0 best (ts-head-arithmetic-slot-env 0 pins prior))
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-row-port-enable-form plane t) env) (if (equal phase 4) 1 0))
                  (implies (equal phase 4)
                           (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row)))
                  (implies (equal phase 1)
                           (and (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                                (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))))))
  :hints (("Goal"
           :use (ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
                 ts-mass-scan-indexed-edge-has-live-pins
                 ts-mass-scan-timeline-arithmetic
                 (:instance ts-mass-scan-ports-only-write-the-current-row-at-sum
                            (phase (ts-mass-scan-phase-at n))
                            (env (ts-head-arithmetic-slot-env n pins prior)))
                 (:instance ts-control-live-read-enables-both-banks-at-its-current-row
                            (phase (ts-mass-scan-phase-at n)) (row (ts-mass-scan-row-at n))
                            (env (ts-head-arithmetic-slot-env n pins prior))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-control-live-phase-p unsigned-byte-p
                                        integer-range-p natp member-equal car-cons cdr-cons
                                        (:e equal) (:e member-equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Compose the score-read and mass-write schedule with the qualified head scan.

(defthmd ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (after (ts-head-arithmetic-slot-state 262144 head-pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0))
             (ts-mass-scan-contacts-at 0 (ts-head-maximum-model-rows 512 frame 0)
               (ts-row-edge-env next-rst next-rx after))))
  :hints (("Goal"
           :use ((:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
                 (:instance ts-head-maximum-indexed-head-clock-is-live (n 262143) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge (n 262143)
                            (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 262143)
                            (pins head-pins) (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth 262143 head-pins))
                            (prior (ts-head-arithmetic-slot-state 262143 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-head-terminal-initializes-the-mass-row
                            (rst (car (nth 262143 head-pins))) (rx (cadr (nth 262143 head-pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-maximum-state-and-phase-are-independent-of-next-pin-sample (pins head-pins))
                 (:instance ts-head-maximum-first-sampler-read-has-the-completed-model-maximum (pins head-pins)))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p ts-mass-scan-contacts-at
                                        (:e ts-mass-scan-row-at) (:e ts-mass-scan-phase-at)
                                        (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-every-contact-follows-the-same-qualified-head
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (env (ts-head-arithmetic-slot-env n mass-pins entry)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (natp n) (<= n 2048) (<= n (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (ts-mass-scan-contacts-at n (ts-head-maximum-model-rows 512 frame 0) env)))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
                            (next-rst (caar mass-pins)) (next-rx (cadar mass-pins)))
                 (:instance ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
                            (pins mass-pins) (best (ts-head-maximum-model-rows 512 frame 0))
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-every-physical-port-follows-the-same-qualified-head
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (env (ts-head-arithmetic-slot-env n mass-pins entry))
         (phase (ts-mass-scan-phase-at n))
         (row (ts-mass-scan-row-at n)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (unsigned-byte-p 11 n) (< n (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-row-port-enable-form plane t) env) (if (equal phase 4) 1 0))
                  (implies (equal phase 4)
                           (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row)))
                  (implies (equal phase 1)
                           (and (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                                (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-qualified-head-hands-off-row-zero-and-model-maximum
                            (next-rst (caar mass-pins)) (next-rx (cadar mass-pins)))
                 (:instance ts-mass-scan-physical-ports-follow-the-scheduled-row
                            (pins mass-pins) (best (ts-head-maximum-model-rows 512 frame 0))
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                                        ts-head-logit-nth-zero-is-car (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
