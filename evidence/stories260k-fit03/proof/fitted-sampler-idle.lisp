; Carry the fitted sampler's idle state from the accepted STEP through vocabulary entry.
(in-package "SV")
(include-book "fitted-request-scores" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-inactive-guard (idle word)
 (let* ((phase (svex-call '=== (list (ts-control-phase-form) 0)))
        (enable (if idle (svex-call '=== (list (ts-launch-observe :busy) 0))
                    (svex-call '< (list (ts-launch-observe :pc) 99))))
        (check (svex-call '?* (list (ts-settings-binary-and (list phase enable)) word 0))))
   (if idle check (ts-product-clock-guarded '(8) (list (ts-launch-observe :pc)) check))))
(defun ts-inactive-check (idle name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-inactive-guard idle (ts-control-next-phase-form)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
  (value `(defthmd ,name
   (equal (svex-eval (ts-inactive-guard ,idle (ts-control-next-phase-form)) env) 0)
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
        (lhs (ts-inactive-guard ,idle (ts-control-next-phase-form))) (rhs 0) (masks nil) (proof ',pf)))
     :in-theory (union-theories '((:e ts-inactive-guard) (:e ts-control-next-phase-form) (:e s14-public-bit-difference)
          (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
          ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-inactive-check t 'ts-inactive-idle-core-cannot-start-the-idle-sampler state))
(make-event (ts-inactive-check nil 'ts-inactive-pre-head-instructions-cannot-start-the-idle-sampler state))


(defthmd ts-inactive-selects-the-old-idle-phase
 (let ((phase (svex-eval (ts-control-phase-form) env))
       (busy (svex-eval (ts-launch-observe :busy) env)) (pc (svex-eval (ts-launch-observe :pc) env)))
  (implies (and (equal phase 0) (if idle (equal busy 0) (and (unsigned-byte-p 8 pc) (< pc 99))))
           (equal (svex-eval (ts-inactive-guard idle word) env) (svex-eval word env))))
 :hints (("Goal" :cases (idle)
   :use ((:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list (ts-control-phase-form) 0)) (svex-call '=== (list (ts-launch-observe :busy) 0)))))
         (:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list (ts-control-phase-form) 0)) (svex-call '< (list (ts-launch-observe :pc) 99)))))
         (:instance ts-product-clock-defined-operands-select-the-term (sizes '(8)) (forms (list (ts-launch-observe :pc)))
            (body (svex-call '?* (list (ts-settings-binary-and (list (svex-call '=== (list (ts-control-phase-form) 0))
                                (svex-call '< (list (ts-launch-observe :pc) 99)))) word 0)))))
   :in-theory (union-theories '(ts-inactive-guard ts-settings-bools-p ts-settings-all-true-p ts-head-clock-eval-constant-test
      ts-head-clock-eval-boolean-mux ts-product-clock-defined-operands-p ts-body-before-head-test unsigned-byte-p integer-range-p
      endp (:e integerp) (:e natp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-inactive-a-decoded-step-or-pre-head-clock-leaves-the-sampler-idle
 (let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (pc (svex-eval (ts-launch-observe :pc) before)))
  (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-control-phase-form) before) 0)
       (or (equal (svex-eval (ts-launch-observe :busy) before) 0) (and (unsigned-byte-p 8 pc) (< pc 99))))
    (equal (svex-eval (ts-control-phase-form) after) 0)))
 :hints (("Goal" :use (ts-control-next-phase-is-observed-at-the-next-clock
      (:instance ts-inactive-idle-core-cannot-start-the-idle-sampler (env (ts-row-edge-env rst rx prior)))
      (:instance ts-inactive-pre-head-instructions-cannot-start-the-idle-sampler (env (ts-row-edge-env rst rx prior)))
      (:instance ts-inactive-selects-the-old-idle-phase (idle t) (word (ts-control-next-phase-form)) (env (ts-row-edge-env rst rx prior)))
      (:instance ts-inactive-selects-the-old-idle-phase (idle nil) (word (ts-control-next-phase-form)) (env (ts-row-edge-env rst rx prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))


(defun ts-inactive-phase (pins prior)
  (svex-eval (ts-control-phase-form) (ts-row-edge-env (caar pins) (cadar pins) prior)))
(defthmd ts-inactive-step-entry-establishes-an-idle-sampler
 (implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
          (equal (ts-inactive-phase pins (ts-row-state-after prior (list rst rx))) 0))
 :hints (("Goal" :use ((:instance ts-inactive-a-decoded-step-or-pre-head-clock-leaves-the-sampler-idle
                      (next-rst (caar pins)) (next-rx (cadar pins))))
    :in-theory (union-theories '(ts-run-accepted-step-p ts-link-core-history-p ts-link-core-row ts-link-packet-row ts-launch-packet-p
       ts-inactive-phase ts-launch-observe ts-head-clock-field nth endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-engine-active-pc-is-defined
  (implies (ts-engine-active-p env)
    (and (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99)))
  :hints (("Goal" :in-theory (union-theories '(ts-engine-active-p ts-product-clock-defined-operands-p ts-body-cursor-forms ts-body-cursor-order
               (:e natp) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-inactive-one-pre-head-clock-preserves-the-sampler-phase
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
     (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (equal (ts-inactive-phase pins prior) 0))
   (equal (ts-inactive-phase (cdr pins) (ts-row-state-after prior (car pins))) 0))
 :hints (("Goal" :use ((:instance ts-inactive-a-decoded-step-or-pre-head-clock-leaves-the-sampler-idle
         (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
        (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
        (:instance ts-engine-active-pc-is-defined (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
    :expand ((ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
    :in-theory (union-theories '(ts-body-current ts-inactive-phase ts-row-state-after endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-inactive-empty-pins
 (implies (not (consp pins)) (and (equal (car pins) nil) (equal (cdr pins) nil)))
 :hints (("Goal" :in-theory (enable car cdr)))))
(defthmd ts-inactive-the-sampler-stays-idle-through-the-pre-head-computation
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior) (equal (ts-inactive-phase pins prior) 0))
      (equal (ts-inactive-phase nil (ts-deadline-state-after pins prior)) 0))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
     :in-theory (union-theories '((:induction ts-run-induct) ts-run-before-head-p ts-run-contacts-p ts-deadline-state-after endp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-run-one-clock-preserves-the-coordinate-agreement ts-inactive-one-pre-head-clock-preserves-the-sampler-phase)
      :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-inactive-phase ts-deadline-state-after ts-inactive-empty-pins endp
          (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t)))


(defun ts-inactive-clear-guard (word)
 (svex-call '?* (list (ts-settings-binary-and
   (list (svex-call '=== (list (ts-control-phase-form) 0))
         (svex-call '=== (list (ts-head-clock-control-word) 354)))) word 0)))
(make-event
 (b* ((lhs (ts-inactive-clear-guard (ts-control-next-phase-form)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
  (value `(defthmd ts-inactive-logit-clearing-does-not-start-the-idle-sampler
   (equal (svex-eval (ts-inactive-clear-guard (ts-control-next-phase-form)) env) 0)
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
      (lhs (ts-inactive-clear-guard (ts-control-next-phase-form))) (rhs 0) (masks nil) (proof ',pf)))
     :in-theory (union-theories '((:e ts-inactive-clear-guard) (:e ts-control-next-phase-form) (:e s14-public-bit-difference)
          (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
          ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(defthmd ts-inactive-clear-age-preserves-the-sampler-state
 (let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-head-entry-clear-at-position-p before pos)
       (equal (svex-eval (ts-control-phase-form) before) 0))
    (equal (svex-eval (ts-control-phase-form) after) 0)))
 :hints (("Goal" :use (ts-control-next-phase-is-observed-at-the-next-clock
  (:instance ts-inactive-logit-clearing-does-not-start-the-idle-sampler (env (ts-row-edge-env rst rx prior)))
  (:instance ts-settings-logical-and-on-booleans (env (ts-row-edge-env rst rx prior))
    (forms (list (svex-call '=== (list (ts-control-phase-form) 0)) (svex-call '=== (list (ts-head-clock-control-word) 354))))))
   :in-theory (union-theories '(ts-head-entry-clear-at-position-p ts-head-entry-eligible-p ts-inactive-clear-guard
        ts-settings-bools-p ts-settings-all-true-p ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
        endp (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-inactive-eval-phase-fields
  (equal (svex-eval (ts-control-phase-fields outer inner) env)
         (ts-control-phase-value (svex-eval outer env) (svex-eval inner env)))
  :hints (("Goal" :in-theory (e/d (ts-control-phase-fields ts-row-pack-bits ts-control-phase-value
                                  svex-eval svex-apply svexlist-eval)
                                 (4vec-concat 4vec-rsh))))))

(local (defthmd ts-inactive-phase-keys-are-not-input-parameters
  (let ((params (caddr (ts-machine-tables))))
    (and (not (svex-env-boundp (s14-public-register-key "phase") params))
         (not (svex-env-boundp (s14-public-register-key '("sampler" . "phase_1")) params))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-inactive-prior-phase-value-is-independent-of-inputs
  (equal (svex-eval (ts-control-phase-registers) (ts-row-edge-env rst rx prior))
         (ts-control-phase-value (svex-env-lookup (s14-public-register-key "phase") prior)
                                 (svex-env-lookup (s14-public-register-key '("sampler" . "phase_1")) prior)))
  :hints (("Goal" :use ts-inactive-phase-keys-are-not-input-parameters
           :in-theory
           (union-theories '(ts-control-phase-registers ts-inactive-eval-phase-fields
                             ts-probability-variable-is-its-environment-binding
                             ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                             svex-env-lookup-of-append (:e s14-public-register-key)
                             (:e equal) (:e svar-p) (:e svar-fix))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))


(defthmd ts-inactive-phase-is-independent-of-the-next-two-input-bits
 (equal (ts-inactive-phase pins prior) (ts-inactive-phase nil prior))
 :hints (("Goal" :in-theory (union-theories '(ts-inactive-phase ts-control-phase-is-the-two-named-registers
            ts-inactive-prior-phase-value-is-independent-of-inputs) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd ts-inactive-prefix-ends-before-scoring
 (let ((s (ts-run-initial cached limit)))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit)
                 (equal (+ 4096 (len prefix)) (ts-deadline-clocks cached limit)))
            (and (ts-body-canonical-active-p s) (ts-run-before-head-p s prefix))))
 :hints (("Goal" :use ((:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit limit))
         (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial cached limit)))
         (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock (first cached) (limit limit))
         (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body (pins prefix) (s (ts-run-initial cached limit))))
     :in-theory (union-theories '(ts-run-initial ts-deadline-from-range nth car-cons cdr-cons (:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-inactive-accepted-step-keeps-the-sampler-idle-at-the-first-logit-clear
 (implies (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
    (equal (ts-inactive-phase clears (ts-clearing-frame rst rx prior prefix)) 0))
 :hints (("Goal" :use ((:instance ts-inactive-phase-is-independent-of-the-next-two-input-bits (pins clears) (prior (ts-clearing-frame rst rx prior prefix)))
         (:instance ts-inactive-step-entry-establishes-an-idle-sampler (pins prefix))
         (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins prefix))
         (:instance ts-inactive-the-sampler-stays-idle-through-the-pre-head-computation
             (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs))))) (pins prefix) (prior (ts-row-state-after prior (list rst rx))))
         (:instance ts-inactive-prefix-ends-before-scoring (limit (loghead 7 (1- (nth 5 regs))))))
   :in-theory (union-theories '(ts-clearing-request-p ts-clearing-frame
               ts-run-accepted-step-p ts-launch-agreement bitops::unsigned-byte-p-of-loghead ts-deadline-from-range
               (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-inactive-window-head-and-tail
  (implies (and (consp history) (ts-head-entry-live-clear-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history)) (< pos 4096)
                (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-inactive-clear-window-provides-the-next-sample
  (implies (and (consp history) (consp (cdr history)) (natp pos)
                (ts-head-entry-live-clear-window-p history prior pos))
           (and (< pos 4095)
                (equal (svex-eval (ts-control-cancel-form)
                                  (ts-row-edge-env (caadr history) (cadadr history)
                                                   (ts-row-state-after prior (car history))))
                       0)))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos)
                           (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history))
                                                              (1+ pos)))
           :in-theory (e/d ()
                           (ts-head-entry-live-clear-window-p ts-row-edge-env ts-row-state-after
                            ts-control-cancel-form svex-eval (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors)
           :do-not-induct t))))


(defthmd ts-inactive-the-sampler-stays-idle-through-logit-clearing
 (let ((env (ts-row-edge-env (caar history) (cadar history) prior)))
  (implies (and (natp pos) (or (endp history) (ts-head-entry-clear-at-position-p env pos))
                (ts-head-entry-live-clear-window-p history prior pos) (equal (ts-inactive-phase history prior) 0))
           (equal (ts-inactive-phase nil (ts-row-replay history prior)) 0)))
 :hints (("Goal" :induct (ts-clearing-window-induct history prior pos)
          :in-theory (union-theories '((:induction ts-clearing-window-induct) ts-row-replay endp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((consp (cdr history)))
          :use (ts-inactive-window-head-and-tail ts-inactive-clear-window-provides-the-next-sample
              (:instance ts-head-entry-live-clear-advances-before-terminal (rst (caar history)) (rx (cadar history))
                         (next-rst (caadr history)) (next-rx (cadadr history)))
              (:instance ts-inactive-clear-age-preserves-the-sampler-state (rst (caar history)) (rx (cadar history))
                         (next-rst (caadr history)) (next-rx (cadadr history))))
          :in-theory (union-theories '(ts-inactive-phase ts-head-clock-state-after-uses-the-two-pin-bits ts-row-replay
                     endp natp (:e integerp) (:e binary-+) (:e <)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)
         ("Subgoal *1/1" :use ((:instance ts-inactive-phase-is-independent-of-the-next-two-input-bits (pins history)))
          :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-inactive-sampler-is-idle-when-the-accepted-step-enters-scoring
 (let ((start (ts-row-replay clears (ts-clearing-frame rst rx prior prefix))))
  (implies (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
           (equal (svex-eval (ts-control-phase-form) (ts-head-arithmetic-slot-env 0 scan start)) 0)))
 :hints (("Goal" :use (ts-inactive-accepted-step-keeps-the-sampler-idle-at-the-first-logit-clear
       ts-clearing-the-accepted-service-request-supplies-the-vocabulary-schedule
       (:instance ts-inactive-the-sampler-stays-idle-through-logit-clearing (history clears) (pos 0) (prior (ts-clearing-frame rst rx prior prefix)))
       (:instance ts-inactive-phase-is-independent-of-the-next-two-input-bits (pins scan) (prior (ts-row-replay clears (ts-clearing-frame rst rx prior prefix)))))
      :in-theory (union-theories '(ts-inactive-phase ts-head-arithmetic-slot-env ts-head-logit-zero-clock-slot-state
                    nth endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-inactive-accepted-step-starts-sampling-at-the-trained-score-maximum
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-clearing-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))))))
 :hints (("Goal" :use (ts-inactive-sampler-is-idle-when-the-accepted-step-enters-scoring
                        ts-clearing-accepted-step-starts-sampling-at-the-maximum-original-model-score)
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
