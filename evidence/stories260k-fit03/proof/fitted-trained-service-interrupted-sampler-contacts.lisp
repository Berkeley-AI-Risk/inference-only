(in-package "SV")
(include-book "fitted-trained-service-body-cancellation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; Keep arithmetic and serial contacts available at a reached, interruptible clock.
(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))


(local (defthmd ts-service-a-cancel-satisfies-the-guard
 (implies (equal (svex-eval (ts-control-cancel-form) env) 1)
    (equal (svex-eval (ts-runidle-cancel) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-cancel ts-kpage-known-equality
          ts-row-eval-of-integer (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-lpos-the-trimmed-clock-history-starts-at-the-first-input
 (implies (posp n)
   (equal (car (ts-fb-ticks n 0 pins)) (nth 0 pins)))
 :hints (("Goal" :expand ((ts-fb-ticks n 0 pins))
  :in-theory (union-theories '(posp zp car-cons (:e zp) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
 (implies (ts-fp-safe-p prior) (ts-div-flags-at-p pins prior))
 :hints (("Goal" :use ((:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (car pins))))
  :in-theory (union-theories '(ts-div-flags-at-p ts-qn-env) (theory 'minimal-theory))))))
(local (defthmd ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
 (implies (ts-dual-lut-ready-p prior) (ts-exp-initial-p pins prior))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (car pins))))
   :in-theory (union-theories '(ts-exp-initial-p ts-exp-state-ready-p ts-dual-lut-idle ts-qn-env
      unsigned-byte-p integer-range-p bitp (:e expt) (:e <) (:e bitp) (:e equal) (:e integerp)) (theory 'minimal-theory))))))
(local (defthmd ts-issue-an-accepted-step-has-its-initial-engines-on-any-positive-prefix
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (history (ts-fb-ticks n 0 pins)))
  (implies (and (posp n) (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape))
   (and (ts-body-canonical-active-p (ts-run-initial cached limit))
        (equal (ts-body-current history start) (ts-run-initial cached limit))
        (ts-iter-engines-match-p history start)
        (ts-div-flags-at-p history start)
        (ts-exp-at-p history start))))
 :hints (("Goal" :use (
    (:instance ts-run-initial-range-is-in-the-program-domain (first cached) (limit (ts-lpos-request-limit regs)))
    (:instance ts-run-decoded-step-establishes-the-model-coordinate
         (pins (ts-fb-ticks n 0 pins)))
    (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step
         (pins (ts-fb-ticks n 0 pins)))
    (:instance ts-lpos-the-initial-safe-flags-are-visible-in-the-engine-contacts
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-lpos-the-initial-idle-lookup-is-visible-in-the-engine-contacts
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)))
    (:instance ts-exp-idle-response-at-step-establishes-the-lookup-invariant
         (pins (ts-fb-ticks n 0 pins))
         (prior (ts-lpos-launched-state rst rx prior)) (limit (ts-lpos-request-limit regs))))
  :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
       ts-lpos-launched-state ts-iter-initial-engines-p ts-lpos-the-trimmed-clock-history-starts-at-the-first-input posp
       bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) (:e equal)
       car-cons cdr-cons (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-qualified-body-prefix-keeps-the-engine-and-exponential-invariants
 (let ((out (ts-row-replay history prior)))
  (implies (and (equal s (ts-body-current history prior))
                (ts-body-canonical-active-p s) (ts-run-before-head-p s history)
                (ts-iter-engines-match-p history prior) (ts-div-flags-at-p history prior)
                (ts-exp-at-p history prior) (ts-exp-contacts-p history prior))
    (and (ts-div-flags-at-p nil out) (ts-iter-engines-match-p nil out) (ts-exp-at-p nil out))))
 :hints (("Goal" :induct (ts-run-induct s history prior)
   :in-theory (union-theories '((:induction ts-run-induct) ts-row-replay ts-run-before-head-p
      ts-exp-contacts-p ts-body-current endp car-cons cdr-cons (:e endp) (:e car) (:e cdr) (:e consp))
      (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-exp-one-body-clock-preserves-the-lookup-and-divider-invariants (pins history)))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-row-replay endp ts-div-flags-at-p ts-iter-engines-match-p ts-exp-at-p
      (:e endp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-the-reached-accepted-body-keeps-the-engine-and-exponential-invariants
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (out (ts-mp-state-at n pins start)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-nc-live-window-p n pins start))
    (and (ts-div-flags-at-p nil out) (ts-iter-engines-match-p nil out) (ts-exp-at-p nil out))))
 :hints (("Goal" :use (
      ts-issue-an-accepted-step-has-its-initial-engines-on-any-positive-prefix
      ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
      ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
      (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
         (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-service-the-qualified-body-prefix-keeps-the-engine-and-exponential-invariants
         (s (ts-run-initial cached (ts-lpos-request-limit regs)))
         (history (ts-fb-ticks n 0 pins)) (prior (ts-lpos-launched-state rst rx prior))))
   :in-theory (union-theories '(posp natp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-each-reached-mass-scan-edge-is-active-and-has-defined-serial-controls
 (let* ((env (ts-head-arithmetic-slot-env n pins prior))
        (start (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 2048) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior 0)
                (ts-mass-scan-contacts-at 0 best start))
     (and (not (ts-service-core-idle-p (svex-eval (ts-control-core-busy-form) env)
                                      (svex-eval (ts-control-phase-form) env)))
          (not (ts-service-core-completion-p (svex-eval (ts-control-phase-form) env)
                                             (svex-eval (ts-settings-commit-row-field) env)))
          (ts-link-core-inputs-p env))))
 :hints (("Goal" :use (
       ts-mass-scan-every-clock-has-the-scheduled-phase-row-and-maximum
       ts-mass-scan-timeline-arithmetic
       (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-head-arithmetic-slot-env n pins prior))))
   :in-theory (union-theories '(ts-mass-scan-contacts-at ts-mass-scan-phase-at ts-service-core-idle-p ts-service-core-completion-p
       natp member-equal unsigned-byte-p integer-range-p (:e expt) (:e unsigned-byte-p) (:e integerp) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-cancelled-commit-payload (fitted)
 (ts-qd-selected (ts-runidle-cancel) (if fitted (ts-link-commit-payload) (svex-quote 0))))
(ts-factor-compare (ts-service-cancelled-commit-payload t) (ts-service-cancelled-commit-payload nil)
                   ts-service-cancel-suppresses-the-selected-token-on-the-serial-interface)

(defthmd ts-service-the-cancelled-crossing-edge-has-defined-serial-controls
 (implies (and (equal (svex-eval (ts-control-cancel-form) env) 1)
               (equal (svex-eval (ts-control-phase-form) env) 9)
               (equal (svex-eval (ts-control-core-busy-form) env) 0)
               (unsigned-byte-p 9 (svex-eval (ts-sampler-current-row-form) env)))
   (ts-link-core-inputs-p env))
 :hints (("Goal" :use (
     ts-service-a-cancel-satisfies-the-guard ts-service-cancel-suppresses-the-selected-token-on-the-serial-interface)
   :in-theory (union-theories '(ts-service-cancelled-commit-payload ts-kpage-select-true ts-link-core-inputs-p
      ts-settings-commit-row-field ts-product-clock-defined-operands-p ts-head-clock-eval-constant-test
      ts-head-clock-eval-boolean-mux ts-row-eval-of-integer endp car-cons cdr-cons
      (:e svex-quote) (:e natp) (:e consp) (:e car) (:e cdr) (:e integerp) (:e unsigned-byte-p) (:e endp) (:e member-equal) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-reached-cdf-edges-keep-the-parser-inputs-defined-through-interruption
 (let ((env (ts-head-arithmetic-slot-env n pins prior)) (start (ts-head-arithmetic-slot-env 0 pins prior)))
  (implies (and (natp n) (<= n 1024) (<= n (len pins))
                (ts-head-clock-uncanceled-window-p pins prior 0)
                (ts-cdf-clock-contacts-at 0 target start)
                (bitp (svex-eval (ts-control-cancel-form) env))
                (implies (and (equal n 1023) (equal (svex-eval (ts-control-cancel-form) env) 0))
                  (unsigned-byte-p 9 (svex-eval (ts-cdf-tape-payload) env))))
     (ts-link-core-inputs-p env)))
 :hints (("Goal" :use (
      ts-cdf-clock-every-clock-has-the-scheduled-phase-row-and-target
      ts-cdf-clock-timeline-arithmetic
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-service-the-cancelled-crossing-edge-has-defined-serial-controls
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-wire-a-typed-live-crossing-with-a-defined-selected-token-supplies-serial-controls
         (env (ts-head-arithmetic-slot-env n pins prior)))
      (:instance ts-cdf-commit-is-one-exactly-on-row-511
         (env (ts-head-arithmetic-slot-env n pins prior)))
      ts-tape-cdf-address-is-the-last-crossing-only-at-1023)
   :cases ((equal n 1024))
   :in-theory (union-theories '(ts-cdf-clock-contacts-at ts-control-live-phase-p acl2::loghead-identity (:e ts-cdf-clock-phase-at)
       bitp natp member-equal unsigned-byte-p integer-range-p
       (:e expt) (:e unsigned-byte-p) (:e loghead) (:e integerp) (:e binary-+) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
