; Qualify the serial edge that can cancel an accepted pre-scoring request.
(in-package "SV")
(include-book "fitted-trained-canonical-service-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-indexed-schedule-prefixes-join
 (implies (and (natp a) (natp b) (natp k))
   (equal (append (ts-fb-ticks a k pins) (ts-fb-ticks b (+ k a) pins))
          (ts-fb-ticks (+ a b) k pins)))
 :hints (("Goal" :induct (ts-fb-ticks a k pins)
           :in-theory (e/d (ts-fb-ticks natp zp binary-append) (nth))))))

(local (defthmd ts-issue-the-next-model-edge-splits-from-the-indexed-prefix
 (implies (natp n)
   (equal (append (ts-fb-ticks n 0 pins) (list (nth n pins)))
          (ts-fb-ticks (1+ n) 0 pins)))
 :hints (("Goal" :use ((:instance ts-issue-indexed-schedule-prefixes-join (a n) (b 1) (k 0)))
   :expand ((:free (k) (ts-fb-ticks 1 k pins)) (:free (k) (ts-fb-ticks 0 k pins)))
   :in-theory (union-theories '(natp fix-of-number acl2::unicity-of-0 acl2::commutativity-of-+
       (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
 (implies (natp n)
   (equal (ts-row-replay (ts-fb-ticks n 0 pins) prior)
          (ts-mp-state-at n pins prior)))
 :hints (("Goal" :use ((:instance ts-fb-replaying-any-interval-reaches-the-same-physical-state (k 0)))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(natp acl2::fix fix-of-number acl2::unicity-of-0 (:e zp) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-a-canonical-cursor-has-the-active-core-busy-bit
 (implies (ts-body-canonical-active-p (ts-body-state env))
   (equal (svex-eval (ts-control-core-busy-form) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-body-canonical-active-p ts-body-state ts-control-core-busy-form
       ts-launch-observe ts-head-clock-field nth car-cons cdr-cons (:e ts-body-cursor-order) (:e member-equal)
       (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-edge-following-an-accepted-pre-scoring-prefix-has-defined-core-controls
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (env (ts-mp-env-at n pins start)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start))
     (and (equal (svex-eval (ts-control-core-busy-form) env) 1)
          (equal (svex-eval (ts-control-phase-form) env) 0)
          (ts-link-core-inputs-p env))))
 :hints (("Goal" :cases ((equal n 0)) :use (
      ts-issue-the-request-entry-has-legal-start-and-limit
      ts-issue-every-accepted-live-prefix-derives-the-arithmetic-source-contacts
      ts-issue-an-accepted-step-reaches-the-exact-prefix-coordinate-from-earlier-operands
      ts-issue-every-elapsed-qualified-prefix-ends-at-a-canonical-pre-scoring-clock
      (:instance ts-service-a-canonical-cursor-has-the-active-core-busy-bit
        (env (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
      (:instance ts-tailserial-the-serial-protocol-inputs-are-defined-on-every-noncrossing-clock-with-a-defined-busy-bit-and-phase
        (env (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
      (:instance ts-tailphase-a-decoded-step-supplies-the-sampler-phase-at-every-reached-pre-scoring-prefix
        (pins (ts-fb-ticks n 0 pins)) (q (nth n pins)))
      (:instance ts-tailphase-an-accepted-serial-step-begins-with-the-physical-sampler-idle (q (nth 0 pins)))
      (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
        (prior (ts-lpos-launched-state rst rx prior))))
   :expand ((:free (st) (ts-mp-state-at 0 pins st)))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit ts-lpos-launched-state ts-mp-env-at
        posp natp (:e zp) (:e natp) (:e integerp) (:e unsigned-byte-p) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-pre-scoring-prefix-includes-the-next-serial-edge-regardless-of-cancellation
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (trace (cons (list rst rx) (ts-fb-ticks (1+ n) 0 pins))))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (natp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start) (ts-qn-bits-p (nth n pins)))
     (ts-link-core-history-p trace prior)))
 :hints (("Goal" :use (
      ts-service-the-edge-following-an-accepted-pre-scoring-prefix-has-defined-core-controls
      ts-issue-an-accepted-uncancelled-pre-scoring-prefix-supplies-the-serial-controls
      ts-issue-the-next-model-edge-splits-from-the-indexed-prefix
      (:instance ts-service-replay-of-an-indexed-body-prefix-reaches-its-fitted-state
        (prior (ts-lpos-launched-state rst rx prior)))
      (:instance ts-tailserial-protocol-qualification-of-adjacent-clock-histories
        (a (cons (list rst rx) (ts-fb-ticks n 0 pins))) (b (list (nth n pins)))))
   :expand ((:free (st) (ts-link-core-history-p (list (nth n pins)) st))
            (:free (st) (ts-link-core-history-p nil st)))
   :in-theory (union-theories '(ts-row-replay ts-lpos-launched-state ts-mp-env-at ts-qn-env ts-qn-bits-p
      ts-fb-ticks natp endp binary-append (:e consp) (:e car) (:e cdr) (:e endp) car-cons cdr-cons (:e binary-+) (:e equal) (:e <))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-when-cancelled (form)
 (ts-qd-selected (ts-runidle-cancel) form))

(defun ts-service-cancelled-control (field fitted)
 (ts-service-when-cancelled
   (if fitted
       (case field
         (:phase (ts-control-next-phase-form))
         (:busy (ts-launch-output :busy))
         (:fault (ts-launch-output :fault))
         (:pc (ts-launch-output :pc))
         (:age (ts-launch-output :age))
         (:cached (ts-launch-word 7 "cached" t))
         (:length (ts-launch-word 8 "length" t))
         (otherwise (svex-quote 0)))
     (svex-quote 0))))

(ts-factor-compare (ts-service-cancelled-control :phase t) (ts-service-cancelled-control :phase nil)
                   ts-service-cancel-resets-the-sampler-phase)
(ts-factor-compare (ts-service-cancelled-control :busy t) (ts-service-cancelled-control :busy nil)
                   ts-service-cancel-clears-core-busy)
(ts-factor-compare (ts-service-cancelled-control :fault t) (ts-service-cancelled-control :fault nil)
                   ts-service-cancel-clears-core-fault)
(ts-factor-compare (ts-service-cancelled-control :pc t) (ts-service-cancelled-control :pc nil)
                   ts-service-cancel-resets-the-program-counter)
(ts-factor-compare (ts-service-cancelled-control :age t) (ts-service-cancelled-control :age nil)
                   ts-service-cancel-resets-the-instruction-age)
(ts-factor-compare (ts-service-cancelled-control :cached t) (ts-service-cancelled-control :cached nil)
                   ts-service-cancel-clears-the-cached-count)
(ts-factor-compare (ts-service-cancelled-control :length t) (ts-service-cancelled-control :length nil)
                   ts-service-cancel-clears-the-tape-length)

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))


(local (defthmd ts-service-a-cancel-satisfies-the-guard
 (implies (equal (svex-eval (ts-control-cancel-form) env) 1)
    (equal (svex-eval (ts-runidle-cancel) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-cancel ts-kpage-known-equality
          ts-row-eval-of-integer (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-cancel-clears-the-registered-layer-and-sampler-controls
 (implies (equal (svex-eval (ts-control-cancel-form) env) 1)
    (and (equal (svex-eval (ts-control-next-phase-form) env) 0)
         (equal (svex-eval (ts-launch-output :busy) env) 0)
         (equal (svex-eval (ts-launch-output :fault) env) 0)
         (equal (svex-eval (ts-launch-output :pc) env) 0)
         (equal (svex-eval (ts-launch-output :age) env) 0)
         (equal (svex-eval (ts-launch-word 7 "cached" t) env) 0)
         (equal (svex-eval (ts-launch-word 8 "length" t) env) 0)))
 :hints (("Goal" :use (ts-service-a-cancel-satisfies-the-guard
    ts-service-cancel-resets-the-sampler-phase ts-service-cancel-clears-core-busy
    ts-service-cancel-clears-core-fault ts-service-cancel-clears-the-cached-count ts-service-cancel-clears-the-tape-length
    ts-service-cancel-resets-the-program-counter ts-service-cancel-resets-the-instruction-age)
   :in-theory (union-theories '(ts-service-cancelled-control ts-service-when-cancelled
       ts-kpage-select-true ts-row-eval-of-integer (:e svex-quote) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-cancel-leaves-the-engines-ready
 (let ((next (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx)
                (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env rst rx prior)) 1))
    (and (ts-fp-safe-p next) (ts-iter-initial-engines-p pins next))))
 :hints (("Goal" :use (
     (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
        (p (car pins)) (prior (ts-row-state-after prior (list rst rx))))
     (:instance ts-div-reset-or-cancel-clears-both-divide-by-zero-flags
        (next-rst (caar pins)) (next-rx (cadar pins)))
     (:instance ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
        (root nil) (next-rst (caar pins)) (next-rx (cadar pins)))
     (:instance ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
        (root t) (next-rst (caar pins)) (next-rx (cadar pins))))
   :in-theory (union-theories '(ts-qn-env ts-iter-initial-engines-p ts-iter-engine-idle-p
      car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e booleanp) (:e unsigned-byte-p) (:e equal))
     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-a-cancel-clock-restores-the-idle-controls-and-arithmetic-readiness
 (let* ((env (ts-row-edge-env rst rx prior))
        (next (ts-row-state-after prior (list rst rx)))
        (after (ts-row-edge-env next-rst next-rx next)))
  (implies (and (bitp rst) (bitp rx)
                (equal (svex-eval (ts-control-cancel-form) env) 1)
                (ts-runidle-lut-word-types-p env))
   (and (equal (svex-eval (ts-launch-observe :busy) after) 0)
        (equal (svex-eval (ts-launch-observe :fault) after) 0)
        (equal (svex-eval (ts-launch-observe :pc) after) 0)
        (equal (svex-eval (ts-launch-observe :age) after) 0)
        (equal (svex-eval (ts-control-phase-form) after) 0)
        (equal (svex-eval (ts-launch-word 7 "cached" nil) after) 0)
        (ts-fp-safe-p next) (ts-iter-initial-engines-p pins next) (ts-dual-lut-ready-p next))))
 :hints (("Goal" :use (
      (:instance ts-service-cancel-clears-the-registered-layer-and-sampler-controls
        (env (ts-row-edge-env rst rx prior)))
      (:instance ts-launch-the-physical-cursor-observes-each-update (field :busy))
      (:instance ts-launch-the-physical-cursor-observes-each-update (field :fault))
      (:instance ts-launch-the-physical-cursor-observes-each-update (field :pc))
      (:instance ts-launch-the-physical-cursor-observes-each-update (field :age))
      (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 7) (name "cached"))
      ts-control-next-phase-is-observed-at-the-next-clock
      ts-service-cancel-leaves-the-engines-ready
      ts-runidle-a-cancelled-or-typed-idle-clock-prepares-the-lookup-pipeline)
   :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
