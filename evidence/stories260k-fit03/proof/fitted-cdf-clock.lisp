(in-package "SV")
(include-book "fitted-sampler-reference-target"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the actual fitted controller and both mass RAM write enables.

(defun ts-cdf-clock-cross-phase ()
  (svex-call '?* (list (svex-call '=== (list (ts-sampler-current-row-form) 511)) 0 8)))

(defun ts-cdf-clock-guarded-cross-phase ()
  (ts-mass-scan-when-row-defined (ts-cdf-clock-cross-phase)))

(ts-control-check 9 t (ts-mass-scan-guarded-sum-next-phase) (ts-cdf-clock-guarded-cross-phase)
                  ts-cdf-clock-cross-returns-to-read-or-idle)
(ts-control-check 9 t (ts-mass-scan-guarded-sum-next-row) (ts-mass-scan-guarded-sum-reference-row)
                  ts-cdf-clock-cross-increments-row)
(ts-control-check 8 t (ts-control-next-row-form) (ts-sampler-current-row-form) ts-cdf-clock-read-keeps-row)
(ts-control-check 8 t (ts-row-fitted-state-form "core_busy") 0 ts-cdf-clock-read-keeps-core-idle)
(ts-control-check 9 t (ts-row-fitted-state-form "core_busy") 0 ts-cdf-clock-cross-keeps-core-idle)
(ts-control-check 8 t (ts-product-clock-next-target-word) (ts-product-clock-target-word)
                  ts-cdf-clock-read-keeps-target)
(ts-control-check 9 t (ts-product-clock-next-target-word) (ts-product-clock-target-word)
                  ts-cdf-clock-cross-keeps-target)
(ts-control-check 5 t (ts-mass-scan-low-write-enable) 0 ts-cdf-clock-sum-draw-keeps-low-bank)
(ts-control-check 5 t (ts-mass-scan-high-write-enable) 0 ts-cdf-clock-sum-draw-keeps-high-bank)
(ts-control-check 6 t (ts-mass-scan-low-write-enable) 0 ts-cdf-clock-rotate-keeps-low-bank)
(ts-control-check 6 t (ts-mass-scan-high-write-enable) 0 ts-cdf-clock-rotate-keeps-high-bank)
(ts-control-check 7 t (ts-mass-scan-low-write-enable) 0 ts-cdf-clock-product-keeps-low-bank)
(ts-control-check 7 t (ts-mass-scan-high-write-enable) 0 ts-cdf-clock-product-keeps-high-bank)
(ts-control-check 8 t (ts-mass-scan-low-write-enable) 0 ts-cdf-clock-read-keeps-low-bank)
(ts-control-check 8 t (ts-mass-scan-high-write-enable) 0 ts-cdf-clock-read-keeps-high-bank)
(ts-control-check 9 t (ts-mass-scan-low-write-enable) 0 ts-cdf-clock-cross-keeps-low-bank)
(ts-control-check 9 t (ts-mass-scan-high-write-enable) 0 ts-cdf-clock-cross-keeps-high-bank)

; Follow every read and crossing edge on the same fitted execution.

(defthmd ts-cdf-clock-cross-computes-the-next-phase-and-row
  (let ((row (svex-eval (ts-sampler-current-row-form) env)))
    (implies (and (ts-control-live-phase-p 9 t env) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-next-phase-form) env) (if (equal row 511) 0 8))
                  (equal (svex-eval (ts-control-next-row-form) env) (loghead 9 (1+ row))))))
  :hints (("Goal"
           :use (ts-cdf-clock-cross-returns-to-read-or-idle
                 ts-cdf-clock-cross-increments-row
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-control-next-phase-form)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-control-next-row-form)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-cdf-clock-cross-phase)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-mass-scan-sum-reference-row)))
                 (:instance ts-head-clock-eval-constant-test (form (ts-sampler-current-row-form)) (n 511))
                 (:instance ts-head-clock-eval-boolean-mux
                            (test (svex-call '=== (list (ts-sampler-current-row-form) 511))) (yes 0) (no 8))
                 (:instance ts-head-clock-eval-width-increment (width 9) (form (ts-sampler-current-row-form))))
           :in-theory (union-theories '(ts-mass-scan-guarded-sum-next-phase ts-mass-scan-guarded-sum-next-row
                                        ts-cdf-clock-guarded-cross-phase ts-mass-scan-guarded-sum-reference-row
                                        ts-cdf-clock-cross-phase ts-mass-scan-sum-reference-row
                                        ts-row-eval-of-integer unsigned-byte-p integer-range-p
                                        (:e member-equal) (:e natp) (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-clock-steps-and-keeps-the-target
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (row (svex-eval (ts-sampler-current-row-form) before)))
    (implies (and (bitp rst) (bitp rx) (member-equal phase '(8 9))
                  (ts-control-live-phase-p phase t before) (unsigned-byte-p 9 row))
             (and (equal (svex-eval (ts-control-phase-form) after)
                         (if (equal phase 9) (if (equal row 511) 0 8) 9))
                  (equal (svex-eval (ts-sampler-current-row-form) after)
                         (if (equal phase 9) (loghead 9 (1+ row)) row))
                  (equal (svex-eval (ts-control-core-busy-form) after) 0)
                  (equal (svex-eval (ts-product-clock-target-word) after)
                         (svex-eval (ts-product-clock-target-word) before)))))
  :hints (("Goal"
           :cases ((equal phase 9))
           :use (ts-control-next-phase-is-observed-at-the-next-clock
                 ts-control-next-row-is-observed-at-the-next-clock
                 ts-control-next-core-busy-comes-from-the-clocked-register
                 ts-product-clock-registers-observe-the-next-fitted-values
                 (:instance ts-cdf-clock-cross-computes-the-next-phase-and-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-mass-read-advances-to-cross (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-cdf-clock-read-keeps-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-cdf-clock-read-keeps-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-cdf-clock-cross-keeps-core-idle (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-cdf-clock-read-keeps-target (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-cdf-clock-cross-keeps-target (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-control-live-phase-p ts-row-eval-of-integer member-equal (:e member-equal)
                                        (:e integerp) car-cons cdr-cons (:e 4vec-concat) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-cdf-clock-phase-at (n)
  (if (equal n 1024) 0 (+ 8 (loghead 1 n))))

(defun ts-cdf-clock-row-at (n)
  (loghead 9 (logtail 1 n)))

(fgl::def-fgl-thm ts-cdf-clock-timeline-arithmetic
  (implies (unsigned-byte-p 10 n)
           (let ((phase (ts-cdf-clock-phase-at n))
                 (row (ts-cdf-clock-row-at n)))
             (and (member-equal phase '(8 9)) (unsigned-byte-p 9 row)
                  (equal (ts-cdf-clock-phase-at (1+ n))
                         (if (equal phase 9) (if (equal row 511) 0 8) 9))
                  (equal (ts-cdf-clock-row-at (1+ n))
                         (if (equal phase 9) (loghead 9 (1+ row)) row)))))
  :rule-classes nil)

(defund ts-cdf-clock-contacts-at (n target env)
  (and (equal (svex-eval (ts-control-phase-form) env) (ts-cdf-clock-phase-at n))
       (equal (svex-eval (ts-sampler-current-row-form) env) (ts-cdf-clock-row-at n))
       (equal (svex-eval (ts-control-core-busy-form) env) 0)
       (equal (svex-eval (ts-product-clock-target-word) env) target)))

(defthmd ts-cdf-clock-indexed-timeline-advances-one-edge
  (let ((before (ts-head-arithmetic-slot-env n pins prior))
        (after (ts-head-arithmetic-slot-env (1+ n) pins prior)))
    (implies (and (unsigned-byte-p 10 n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-cdf-clock-contacts-at n target before))
             (ts-cdf-clock-contacts-at (1+ n) target after)))
  :hints (("Goal"
           :use (ts-cdf-clock-timeline-arithmetic ts-mass-scan-indexed-edge-has-live-pins
                 ts-head-logit-slot-state-is-advanced-by-one-sample
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n pins))
                            (prior (ts-head-arithmetic-slot-state n pins prior)))
                 (:instance ts-cdf-clock-steps-and-keeps-the-target
                            (phase (ts-cdf-clock-phase-at n))
                            (rst (car (nth n pins))) (rx (cadr (nth n pins)))
                            (next-rst (car (nth (1+ n) pins))) (next-rx (cadr (nth (1+ n) pins)))
                            (prior (ts-head-arithmetic-slot-state n pins prior))))
           :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-head-arithmetic-slot-env
                                        ts-control-live-phase-p unsigned-byte-p integer-range-p natp
                                        (:e integerp) (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
  (implies (and (natp n) (<= n 1024) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior 0)
                (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior)))
           (ts-cdf-clock-contacts-at n target (ts-head-arithmetic-slot-env n pins prior)))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state n pins prior)
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-cdf-clock-indexed-timeline-advances-one-edge (n (1- n))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(zp natp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd ts-cdf-clock-draw-product-and-selection-keep-both-mass-banks
  (implies (and (member-equal phase '(5 6 7 8 9)) (ts-control-live-phase-p phase t env)
                (member-equal plane '(0 1)))
           (equal (svex-eval (ts-row-port-enable-form plane t) env) 0))
  :hints (("Goal" :cases ((equal plane 0) (equal phase 5) (equal phase 6) (equal phase 7) (equal phase 8))
           :use (ts-cdf-clock-sum-draw-keeps-low-bank
                 ts-cdf-clock-sum-draw-keeps-high-bank
                 ts-cdf-clock-rotate-keeps-low-bank
                 ts-cdf-clock-rotate-keeps-high-bank
                 ts-cdf-clock-product-keeps-low-bank
                 ts-cdf-clock-product-keeps-high-bank
                 ts-cdf-clock-read-keeps-low-bank
                 ts-cdf-clock-read-keeps-high-bank
                 ts-cdf-clock-cross-keeps-low-bank
                 ts-cdf-clock-cross-keeps-high-bank)
           :in-theory (union-theories '(ts-mass-scan-low-write-enable ts-mass-scan-high-write-enable
                                        ts-row-eval-of-integer member-equal car-cons cdr-cons
                                        (:e member-equal) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-clock-fitted-ports-read-the-scheduled-mass-row
  (let* ((env (ts-head-arithmetic-slot-env n pins prior))
         (phase (ts-cdf-clock-phase-at n))
         (row (ts-cdf-clock-row-at n)))
    (implies (and (unsigned-byte-p 10 n) (< n (len pins))
                  (ts-head-clock-uncanceled-window-p pins prior 0)
                  (ts-cdf-clock-contacts-at 0 target (ts-head-arithmetic-slot-env 0 pins prior))
                  (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-row-port-enable-form plane t) env) 0)
                  (implies (equal phase 8)
                           (and (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                                (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))))))
  :hints (("Goal"
           :use (ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
                 ts-mass-scan-indexed-edge-has-live-pins ts-cdf-clock-timeline-arithmetic
                 (:instance ts-cdf-clock-draw-product-and-selection-keep-both-mass-banks
                            (phase (ts-cdf-clock-phase-at n)) (env (ts-head-arithmetic-slot-env n pins prior)))
                 (:instance ts-control-live-read-enables-both-banks-at-its-current-row
                            (phase (ts-cdf-clock-phase-at n)) (row (ts-cdf-clock-row-at n))
                            (env (ts-head-arithmetic-slot-env n pins prior))))
           :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-control-live-phase-p unsigned-byte-p
                                        integer-range-p natp member-equal car-cons cdr-cons
                                        (:e equal) (:e member-equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Use the target produced by the preceding head, mass, draw, and product clocks.

(defthmd ts-cdf-clock-initial-slot
  (equal (ts-head-arithmetic-slot-env 0 pins prior)
         (ts-row-edge-env (car (nth 0 pins)) (cadr (nth 0 pins)) prior))
  :hints (("Goal" :expand ((ts-head-arithmetic-slot-state 0 pins prior))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env (:e zp)) (theory 'minimal-theory)))))

(defthmd ts-cdf-clock-qualified-run-reads-each-row-with-the-reference-target
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-start (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (draw-sum (ts-row-edge-env rst rx draw-start))
         (sum-state (ts-row-state-after draw-start (list rst rx)))
         (rotate (ts-row-edge-env rotate-rst rotate-rx sum-state))
         (product-state (ts-row-state-after sum-state (list rotate-rst rotate-rx)))
         (selection (ts-row-replay product-pins product-state))
         (env (ts-head-arithmetic-slot-env n cdf-pins selection))
         (lo (svex-eval (ts-draw-state-low) draw-sum))
         (hi (svex-eval (ts-draw-state-high) draw-sum))
         (word (acl2::ts-draw (list lo hi)))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))
         (total (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw-sum) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (unsigned-byte-p 64 lo) (unsigned-byte-p 64 hi)
                  (equal (len product-pins) 64)
                  (ts-head-clock-uncanceled-window-p product-pins product-state 0)
                  (ts-head-clock-uncanceled-window-p cdf-pins selection 0)
                  (natp n) (<= n 1024) (<= n (len cdf-pins)) (member-equal plane '(0 1)))
             (and (equal (svex-eval (ts-control-phase-form) env) (ts-cdf-clock-phase-at n))
                  (equal (svex-eval (ts-sampler-current-row-form) env) (ts-cdf-clock-row-at n))
                  (equal (svex-eval (ts-control-core-busy-form) env) 0)
                  (equal (svex-eval (ts-product-clock-target-word) env) (acl2::ts-target word total))
                  (implies (and (< n 1024) (< n (len cdf-pins)))
                           (and (equal (svex-eval (ts-row-port-enable-form plane t) env) 0)
                                (implies (equal (ts-cdf-clock-phase-at n) 8)
                                         (and (equal (svex-eval (ts-row-port-enable-form plane nil) env) 1)
                                              (equal (svex-eval (ts-row-port-base-form plane nil) env)
                                                     (* 32 (ts-cdf-clock-row-at n))))))))))
  :hints (("Goal"
           :use ((:instance ts-product-clock-draw-and-masses-feed-the-reference-target
                            (next-rst (car (nth 0 cdf-pins))) (next-rx (cadr (nth 0 cdf-pins))))
                 (:instance ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
                            (pins cdf-pins) (prior (ts-row-replay product-pins
                                      (ts-row-state-after
                                       (ts-row-state-after
                                        (ts-head-arithmetic-slot-state 2048 mass-pins
                                         (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                        (list rst rx))
                                       (list rotate-rst rotate-rx))))
                            (target (svex-eval (ts-product-clock-target-word)
                                     (ts-head-arithmetic-slot-env 0 cdf-pins (ts-row-replay product-pins
                                      (ts-row-state-after
                                       (ts-row-state-after
                                        (ts-head-arithmetic-slot-state 2048 mass-pins
                                         (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                        (list rst rx))
                                       (list rotate-rst rotate-rx)))))))
                 (:instance ts-cdf-clock-fitted-ports-read-the-scheduled-mass-row
                            (pins cdf-pins) (prior (ts-row-replay product-pins
                                      (ts-row-state-after
                                       (ts-row-state-after
                                        (ts-head-arithmetic-slot-state 2048 mass-pins
                                         (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                        (list rst rx))
                                       (list rotate-rst rotate-rx))))
                            (target (svex-eval (ts-product-clock-target-word)
                                     (ts-head-arithmetic-slot-env 0 cdf-pins (ts-row-replay product-pins
                                      (ts-row-state-after
                                       (ts-row-state-after
                                        (ts-head-arithmetic-slot-state 2048 mass-pins
                                         (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
                                        (list rst rx))
                                       (list rotate-rst rotate-rx))))))))
           :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-cdf-clock-initial-slot
                                        (:e ts-cdf-clock-phase-at) (:e ts-cdf-clock-row-at)
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
