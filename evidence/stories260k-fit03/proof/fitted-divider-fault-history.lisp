; Locate the five variable divider operands and carry the two fitted fault flags through STEP.
(in-package "SV")
(include-book "fitted-engine-deadlines" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-div-flag (fault next)
 (ts-launch-word 1 (if fault '("core" . "div_fault") '("core" "divider" . "divide_by_zero_q")) next))
(defun ts-div-source (kind)
 (case kind (:sum (ts-launch-word 40 '("core" . "sum_q") nil))
            (:a (ts-launch-word 64 '("core" . "a_operand") nil))
            (otherwise (ts-launch-word 48 '("core" . "den_operand") nil))))
(defun ts-div-source-case (pc)
 (cond ((member-equal pc '(8 65 96)) :den) ((equal pc 52) :sum) ((equal pc 82) :a) (t nil)))
(defun ts-div-choice (pc fallback)
 (if (endp pc) fallback
  (let* ((at (car pc)) (kind (ts-div-source-case at)) (word (ts-div-source kind))
         (positive (m5d-vg-test '< 0 word))
         (checked (ts-product-clock-guarded (list (case kind (:sum 40) (:a 64) (otherwise 48))) (list word) positive)))
     (ts-slow-select (m5d-vg-test '=== (ts-launch-observe :pc) at) checked (ts-div-choice (cdr pc) fallback)))))
(defun ts-div-issue-safe ()
 (ts-slow-select (m5d-vg-test '=== (ts-launch-observe :age) 2) (ts-div-choice '(8 52 65 82 96) 1) 1))
(defun ts-div-safe-guard (fault term)
 (let ((flags (ts-settings-binary-and (list (svex-call '=== (list (ts-div-flag nil nil) 0))
                           (svex-call '=== (list (ts-div-flag t nil) 0))))))
   (svex-call '?* (list flags
     (if fault term
       (ts-product-clock-guarded '(8 7) (list (ts-launch-observe :pc) (ts-launch-observe :age))
         (ts-slow-select (m5d-vg-test '< (ts-launch-observe :pc) 99)
                         (ts-slow-select (ts-div-issue-safe) term 0) 0))) 0))))

(defun ts-div-live-guard (fault term) (ts-slow-guard nil (ts-div-safe-guard fault term)))
(defun ts-div-check-live (fault name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-div-live-guard fault (ts-div-flag fault t))) (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
  (value `(defthmd ,name (equal (svex-eval (ts-div-live-guard ',fault (ts-div-flag ',fault t)) env) 0)
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                      (lhs (ts-div-live-guard ',fault (ts-div-flag ',fault t))) (rhs 0) (masks nil) (proof ',pf)))
       :in-theory (union-theories '((:e ts-div-live-guard) (:e ts-div-flag) (:e s14-public-bit-difference)
          (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
           ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-div-check-live t 'ts-div-no-pending-zero-preserves-the-fitted-fault-flag state))
(make-event (ts-div-check-live nil 'ts-div-qualified-operand-preserves-the-fitted-zero-flag state))

(local
 (defthmd ts-div-eval-equality
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))


(local (defthmd ts-div-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-div-select-with-positive-bit
 (implies (equal (svex-eval a env) 1)
   (equal (svex-eval (svex-call '?* (list a b c)) env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*)))))
(local (defthmd ts-div-guard-selects-a-defined-engine-transition
 (implies (ts-slow-input-ready-p root env)
       (equal (svex-eval (ts-slow-guard root term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-slow-input-ready-p ts-slow-guard
          ts-product-clock-defined-operands-select-the-term ts-product-clock-defined-operands-p
          ts-div-eval-equality ts-div-select-with-positive-bit ts-head-clock-eval-boolean-mux ts-slow-width
          ts-head-clock-eval-constant-test ts-div-bitand ts-row-eval-of-integer
          endp (:e natp) (:e integerp) bitp (:e 4vec-bitand) (:e unsigned-byte-p) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
            (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd ts-div-eval-select
 (equal (svex-eval (ts-slow-select a b c) env) (4vec-? (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (ts-slow-select svex-eval svexlist-eval svex-apply) (4vec-?))))))
(local (defthmd ts-div-selected-one-or-zero
 (and (equal (4vec-? 1 a b) (4vec-fix a)) (equal (4vec-? 0 a b) (4vec-fix b)))
 :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))
(local (defthmd ts-div-eval-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(defun ts-div-source-ready-p (env)
 (let* ((pc (svex-eval (ts-launch-observe :pc) env)) (age (svex-eval (ts-launch-observe :age) env))
        (kind (ts-div-source-case pc)) (word (svex-eval (ts-div-source kind) env)))
   (implies (and kind (equal age 2))
      (and (unsigned-byte-p (case kind (:sum 40) (:a 64) (otherwise 48)) word) (< 0 word)))))
(defun ts-div-safe-flags-p (env)
 (and (equal (svex-eval (ts-div-flag nil nil) env) 0) (equal (svex-eval (ts-div-flag t nil) env) 0)))
(defthmd ts-div-value-test-at-the-five-variable-denominators
 (implies (ts-div-source-ready-p env) (equal (svex-eval (ts-div-issue-safe) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-div-source-ready-p ts-div-issue-safe ts-div-choice ts-div-source-case
      ts-div-eval-select ts-div-selected-one-or-zero ts-div-eval-equality ts-div-eval-less-than ts-row-eval-of-integer
      ts-product-clock-defined-operands-select-the-term ts-product-clock-defined-operands-p
      4vec-fix-of-4vec 4vec-p-when-integerp unsigned-byte-p integer-range-p member-equal endp
      (:e ts-div-source-case) (:e bitp) (:e integerp) (:e natp) (:e expt) (:e 4vec-fix) (:e 4vec-?) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-div-a-legal-clock-selects-the-guarded-fitted-flags
 (implies (and (ts-slow-input-ready-p nil env) (ts-div-safe-flags-p env)
           (or fault (and (< (svex-eval (ts-launch-observe :pc) env) 99) (ts-div-source-ready-p env))))
     (equal (svex-eval (ts-div-live-guard fault term) env) (svex-eval term env)))
 :hints (("Goal" :cases (fault)
   :use ((:instance ts-settings-logical-and-on-booleans
           (forms (list (svex-call '=== (list (ts-div-flag nil nil) 0)) (svex-call '=== (list (ts-div-flag t nil) 0)))))
         ts-div-value-test-at-the-five-variable-denominators)
   :in-theory (union-theories '(ts-div-live-guard ts-div-guard-selects-a-defined-engine-transition
      ts-div-safe-guard ts-div-safe-flags-p ts-slow-input-ready-p ts-div-eval-select ts-div-eval-less-than
      ts-settings-bools-p ts-settings-all-true-p ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
      ts-product-clock-defined-operands-select-the-term ts-product-clock-defined-operands-p ts-row-eval-of-integer ts-div-selected-one-or-zero
      4vec-fix-of-4vec return-type-of-svex-eval.val unsigned-byte-p integer-range-p endp (:e integerp) (:e natp) (:e 4vec-fix) (:e 4vec-?) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-div-reset-guard (term)
 (svex-call '?* (list (svex-call '=== (list (ts-control-cancel-form) 1)) term 0)))
(defun ts-div-check-clear (fault name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-div-reset-guard (ts-div-flag fault t)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
     (value `(defthmd ,name
        (equal (svex-eval (ts-div-reset-guard (ts-div-flag ',fault t)) env) 0)
        :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
            (lhs (ts-div-reset-guard (ts-div-flag ',fault t))) (rhs 0) (masks nil) (proof ',pf)))
          :in-theory (union-theories '((:e ts-div-reset-guard) (:e ts-div-flag) (:e s14-public-bit-difference)
             (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
             ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(make-event (ts-div-check-clear nil 'ts-div-reset-clears-the-pending-zero-flag state))
(make-event (ts-div-check-clear t 'ts-div-reset-clears-the-output-fault-flag state))
(defthmd ts-div-reading-a-flag-observes-the-preceding-write
  (implies (and (member-equal name '(("core" . "div_fault") ("core" "divider" . "divide_by_zero_q")))
                (equal width 1) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-div-the-two-observed-flags-follow-the-real-edge
 (implies (and (bitp rst) (bitp rx))
   (equal (svex-eval (ts-div-flag fault nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
          (svex-eval (ts-div-flag fault t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :cases (fault) :in-theory (union-theories '(ts-div-flag ts-div-reading-a-flag-observes-the-preceding-write
     (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-div-reset-or-cancel-clears-both-divide-by-zero-flags
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) before) 1)) (ts-div-safe-flags-p after)))
 :hints (("Goal" :use ((:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t))
      (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil))
      (:instance ts-div-reset-clears-the-pending-zero-flag (env (ts-row-edge-env rst rx prior)))
      (:instance ts-div-reset-clears-the-output-fault-flag (env (ts-row-edge-env rst rx prior))))
   :in-theory (union-theories '(ts-div-safe-flags-p ts-div-reset-guard ts-head-clock-eval-boolean-mux ts-head-clock-eval-constant-test
          (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-slow-input-ready-p nil before) (< (svex-eval (ts-launch-observe :pc) before) 99)
                (ts-div-safe-flags-p before) (ts-div-source-ready-p before)) (ts-div-safe-flags-p after)))
 :hints (("Goal" :use ((:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t))
       (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil))
       (:instance ts-div-no-pending-zero-preserves-the-fitted-fault-flag (env (ts-row-edge-env rst rx prior)))
       (:instance ts-div-qualified-operand-preserves-the-fitted-zero-flag (env (ts-row-edge-env rst rx prior)))
       (:instance ts-div-a-legal-clock-selects-the-guarded-fitted-flags (fault t) (term (ts-div-flag t t)) (env (ts-row-edge-env rst rx prior)))
       (:instance ts-div-a-legal-clock-selects-the-guarded-fitted-flags (fault nil) (term (ts-div-flag nil t)) (env (ts-row-edge-env rst rx prior))))
    :in-theory (union-theories '(ts-div-safe-flags-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-div-extra-contacts-p (env)
 (and (ts-div-source-ready-p env)
      (implies (and (equal (ts-engine-op env) 2) (equal (svex-eval (ts-launch-observe :age) env) 2))
               (ts-engine-lut-ready-p env))))
(defun ts-div-contacts-p (pins prior)
 (if (endp pins) t
  (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
   (and (bitp (car p)) (bitp (cadr p)) (equal (svex-eval (ts-control-cancel-form) env) 0)
        (ts-div-extra-contacts-p env) (ts-div-contacts-p (cdr pins) (ts-row-state-after prior p))))))
(defun ts-div-flags-at-p (pins prior)
 (ts-div-safe-flags-p (ts-row-edge-env (caar pins) (cadar pins) prior)))
(defthmd ts-div-the-source-contacts-imply-the-retirement-condition
 (implies (and (ts-div-safe-flags-p env) (ts-div-extra-contacts-p env)) (ts-iter-extra-contacts-p env))
 :hints (("Goal" :in-theory (union-theories '(ts-div-safe-flags-p ts-div-extra-contacts-p ts-iter-extra-contacts-p
                           ts-div-flag ts-engine-core-bit car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd ts-div-a-nonempty-program-prefix-is-before-scoring
 (implies (and (consp pins) (ts-run-before-head-p s pins)) (< (nth 2 s) 99))
 :hints (("Goal" :expand ((ts-run-before-head-p s pins)) :in-theory (union-theories '(endp) (theory 'minimal-theory))
        :do-not-induct t))))
(defthmd ts-div-one-legal-program-clock-preserves-the-fault-and-engine-invariants
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-iter-engines-match-p pins prior) (ts-div-flags-at-p pins prior) (ts-div-contacts-p pins prior))
    (let ((after (ts-row-state-after prior (car pins))))
     (and (ts-iter-extra-contacts-p (ts-row-edge-env (caar pins) (cadar pins) prior))
          (equal (ts-body-current (cdr pins) after) (ts-body-next-coordinate s))
          (ts-body-canonical-active-p (ts-body-next-coordinate s))
          (ts-div-flags-at-p (cdr pins) after)
          (ts-iter-engines-match-p (cdr pins) after))))
 :hints (("Goal" :use (ts-div-a-nonempty-program-prefix-is-before-scoring ts-run-domain-preserved-by-the-program
      (:instance ts-div-the-source-contacts-imply-the-retirement-condition (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil) (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-engine-active-pc-is-defined (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins))))
    :expand ((ts-div-contacts-p pins prior) (:free (ss) (ts-run-before-head-p ss pins)))
    :in-theory (union-theories '(ts-body-current ts-div-extra-contacts-p ts-div-flags-at-p ts-iter-engines-match-p ts-head-clock-state-after-uses-the-two-pin-bits
                    (:e booleanp) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-div-the-five-variable-sources-suffice-through-every-pre-scoring-clock
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (ts-run-before-head-p s pins)
               (ts-iter-engines-match-p pins prior) (ts-div-flags-at-p pins prior) (ts-div-contacts-p pins prior))
    (ts-iter-contacts-p pins prior))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
    :in-theory (union-theories '((:induction ts-run-induct) ts-run-before-head-p ts-div-contacts-p ts-iter-contacts-p endp)
                        (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-div-one-legal-program-clock-preserves-the-fault-and-engine-invariants)
     :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-div-prefix-ends-before-scoring
 (let ((s (ts-run-initial cached limit)))
   (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit)
                 (equal (+ 4096 (len prefix)) (ts-deadline-clocks cached limit)))
            (and (ts-body-canonical-active-p s) (ts-run-before-head-p s prefix))))
 :hints (("Goal" :use ((:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit limit))
         (:instance ts-deadline-count-is-the-difference-of-reference-budgets (s (ts-run-initial cached limit)))
         (:instance ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock (first cached) (limit limit))
         (:instance ts-deadline-a-prefix-within-the-count-stays-in-the-body (pins prefix) (s (ts-run-initial cached limit))))
     :in-theory (union-theories '(ts-run-initial ts-deadline-from-range nth car-cons cdr-cons (:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(defun ts-div-request-p (rst rx prior receiver regs transmitter cached prefix clears scan)
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx)))
        (frame (ts-clearing-frame rst rx prior prefix)))
  (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
       (equal (+ 4096 (len prefix)) (ts-deadline-clocks cached limit)) (ts-iter-initial-engines-p prefix after)
       (ts-div-flags-at-p prefix after) (ts-div-contacts-p prefix after)
       (equal (len clears) 4096) (ts-clearing-clock-pins-p clears frame)
       (equal (len scan) 262144) (ts-clearing-clock-pins-p scan (ts-row-replay clears frame)))))
(defthmd ts-div-the-decoded-request-has-no-divider-fault-at-retirement
 (implies (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
          (ts-iter-request-p rst rx prior receiver regs transmitter cached prefix clears scan))
 :hints (("Goal" :use ((:instance ts-div-prefix-ends-before-scoring (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins prefix))
       (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step (pins prefix))
       (:instance ts-div-the-five-variable-sources-suffice-through-every-pre-scoring-clock
         (pins prefix) (prior (ts-row-state-after prior (list rst rx))) (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))))))
    :in-theory (union-theories '(ts-div-request-p ts-iter-request-p ts-run-accepted-step-p ts-launch-agreement
                         bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-div-the-five-operand-sites-suffice-for-every-trained-score
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs)))) (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) scan start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
  (implies (and (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
                (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
     (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
          (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
          (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
          (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
          (equal (svex-eval (ts-sampler-write-data-form plane) store)
                 (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word))))))
 :hints (("Goal" :use (ts-div-the-decoded-request-has-no-divider-fault-at-retirement
                        ts-iter-decoded-step-scores-all-tokens-with-the-derived-engine-handshakes)
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-div-the-five-operand-sites-suffice-for-the-sampler-maximum
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))))))
 :hints (("Goal" :use (ts-div-the-decoded-request-has-no-divider-fault-at-retirement
                        ts-iter-decoded-step-starts-sampling-with-the-derived-engine-handshakes)
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
