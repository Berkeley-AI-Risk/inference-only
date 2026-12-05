(in-package "SV")
(include-book "fitted-sampler-mass-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; In fit03 the named phase bits come from two physical state words.
(defun ts-control-phase-fields (outer inner)
  (ts-row-pack-bits (list outer inner (svex-call 'rsh (list 1 inner))
                         (svex-call 'rsh (list 3 outer)))))

(defun ts-control-phase-form ()
  (ts-row-pack-bits
   (list (ts-row-pre-contact-term "phase[0]") (ts-row-pre-contact-term "phase[1]")
         (ts-row-pre-contact-term "phase[2]") (ts-row-pre-contact-term "phase[3]"))))

(defun ts-control-next-phase-form ()
  (ts-control-phase-fields (ts-row-fitted-state-form "phase")
                           (ts-row-fitted-state-form '("sampler" . "phase_1"))))

(defun ts-control-cancel-form ()
  (ts-row-pre-contact-term "cancel_or_reset"))

(defun ts-control-core-busy-form ()
  (ts-row-pre-contact-term "core_busy"))

(defund ts-control-live-phase-p (phase idle env)
  (and (equal (svex-eval (ts-control-phase-form) env) phase)
       (equal (svex-eval (ts-control-cancel-form) env) 0)
       (or (not idle) (equal (svex-eval (ts-control-core-busy-form) env) 0))))

(defun ts-control-phase-guard (phase idle)
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-control-phase-form) (svex-quote phase)))
                   (svex-call 'bitand
                              (list (svex-call '=== (list (ts-control-cancel-form) 0))
                                    (if idle
                                        (svex-call '=== (list (ts-control-core-busy-form) 0))
                                      -1))))))

(defun ts-control-guarded (phase idle form)
  (svex-call '?* (list (ts-control-phase-guard phase idle) form 0)))

(local (defthmd ts-control-test-conjunction
  (implies (and (integerp phase) (equal (svex-eval phase-form env) phase)
                (equal (svex-eval cancel-form env) 0)
                (or (not idle) (equal (svex-eval busy-form env) 0)))
           (equal
            (svex-eval
             (svex-call 'bitand
                        (list (svex-call '=== (list phase-form (svex-quote phase)))
                              (svex-call 'bitand
                                         (list (svex-call '=== (list cancel-form 0))
                                               (if idle (svex-call '=== (list busy-form 0)) -1)))))
             env)
            -1))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitand)))))

(defthmd ts-control-live-phase-removes-guard
  (implies (and (integerp phase) (ts-control-live-phase-p phase idle env))
           (equal (svex-eval (ts-control-guarded phase idle form) env)
                  (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-control-test-conjunction
                                   (phase-form (ts-control-phase-form))
                                   (cancel-form (ts-control-cancel-form))
                                   (busy-form (ts-control-core-busy-form)))
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-control-phase-guard phase idle))))
           :in-theory (union-theories '(ts-control-live-phase-p ts-control-guarded ts-control-phase-guard)
                                      (theory 'minimal-theory)))))

(defun ts-control-prove-case (phase idle actual expected lhs-term rhs-term name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-control-guarded phase idle actual))
       (rhs (ts-control-guarded phase idle expected))
       (- (cw "Checking sampled controller case ~x0 at phase ~x1.~%" name phase))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (implies (ts-control-live-phase-p ,phase ,idle env)
                 (equal (svex-eval ,lhs-term env) (svex-eval ,rhs-term env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-control-guarded ,phase ,idle ,lhs-term))
                                  (rhs (ts-control-guarded ,phase ,idle ,rhs-term))
                                  (masks nil) (proof ',proof))
                        (:instance ts-control-live-phase-removes-guard
                                   (phase ,phase) (idle ,idle) (form ,lhs-term))
                        (:instance ts-control-live-phase-removes-guard
                                   (phase ,phase) (idle ,idle) (form ,rhs-term)))
                 :in-theory (union-theories '(,@(and (consp lhs-term) (list (list :e (car lhs-term))))
                                              ,@(and (consp rhs-term) (list (list :e (car rhs-term))))
                                              (:e ts-control-guarded)
                                              (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                              (:e svar-boolmasks-p) (:e integerp)
                                              ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not '(preprocess)
                 :do-not-induct t))))))

(defmacro ts-control-check (phase idle actual expected name)
  `(make-event (ts-control-prove-case ,phase ,idle ,actual ,expected
                                      ',actual ',expected ',name state)))

(ts-control-check 3 nil (ts-control-next-phase-form) 4 ts-control-lookup-advances-to-sum)
(ts-control-check 1 nil (ts-control-next-phase-form) 2 ts-control-score-read-advances-to-gap)
(ts-control-check 2 nil (ts-control-next-phase-form) 3 ts-control-gap-advances-to-lookup)
(ts-control-check 8 nil (ts-control-next-phase-form) 9 ts-control-mass-read-advances-to-cross)
(ts-control-check 4 t (ts-sampler-store-score-form) 0 ts-control-sum-with-idle-core-does-not-write-a-score)
(ts-control-check 4 nil (ts-sampler-store-mass-form) 1 ts-control-sum-selects-the-mass-write)
(ts-control-check 3 nil (ts-probability-contact 0 "CE" nil) 1 ts-control-lookup-enables-probability-rom)
(ts-control-check 1 nil (ts-row-port-enable-form 0 nil) 1 ts-control-score-read-enables-low-bank)
(ts-control-check 1 nil (ts-row-port-enable-form 1 nil) 1 ts-control-score-read-enables-high-bank)
(ts-control-check 8 nil (ts-row-port-enable-form 0 nil) 1 ts-control-mass-read-enables-low-bank)
(ts-control-check 8 nil (ts-row-port-enable-form 1 nil) 1 ts-control-mass-read-enables-high-bank)

(defun ts-control-phase-registers ()
  (ts-control-phase-fields (svex-var (s14-public-register-key "phase"))
                           (svex-var (s14-public-register-key '("sampler" . "phase_1")))))

(local (defthmd ts-control-phase-alias-binding
  (equal (svex-rewrite-top (ts-control-phase-form))
         (svex-rewrite-top (ts-control-phase-registers)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-control-phase-form) (:e ts-control-phase-registers)
                                               (:e svex-rewrite-top) (:e equal))
                                             (theory 'minimal-theory))))))

(defthmd ts-control-phase-is-the-two-named-registers
  (equal (svex-eval (ts-control-phase-form) env)
         (svex-eval (ts-control-phase-registers) env))
  :hints (("Goal" :use (ts-control-phase-alias-binding
                        (:instance svex-rewrite-top-correct (x (ts-control-phase-form)))
                        (:instance svex-rewrite-top-correct (x (ts-control-phase-registers))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess))))

(defun ts-control-phase-value (outer inner)
  (4vec-concat 1 outer
    (4vec-concat 1 inner
      (4vec-concat 1 (4vec-rsh 1 inner)
        (4vec-concat 1 (4vec-rsh 3 outer) 0)))))

(local (defthmd ts-control-eval-phase-fields
  (equal (svex-eval (ts-control-phase-fields outer inner) env)
         (ts-control-phase-value (svex-eval outer env) (svex-eval inner env)))
  :hints (("Goal" :in-theory (e/d (ts-control-phase-fields ts-row-pack-bits ts-control-phase-value
                                  svex-eval svex-apply svexlist-eval)
                                 (4vec-concat 4vec-rsh))))))

(local (defthmd ts-control-phase-keys-are-not-input-parameters
  (let ((params (caddr (ts-machine-tables))))
    (and (not (svex-env-boundp (s14-public-register-key "phase") params))
         (not (svex-env-boundp (s14-public-register-key '("sampler" . "phase_1")) params))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-control-prior-phase-value-is-independent-of-inputs
  (equal (svex-eval (ts-control-phase-registers) (ts-row-edge-env rst rx prior))
         (ts-control-phase-value (svex-env-lookup (s14-public-register-key "phase") prior)
                                 (svex-env-lookup (s14-public-register-key '("sampler" . "phase_1")) prior)))
  :hints (("Goal" :use ts-control-phase-keys-are-not-input-parameters
           :in-theory
           (union-theories '(ts-control-phase-registers ts-control-eval-phase-fields
                             ts-probability-variable-is-its-environment-binding
                             ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                             svex-env-lookup-of-append (:e s14-public-register-key)
                             (:e equal) (:e svar-p) (:e svar-fix))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-control-next-phase-is-observed-at-the-next-clock
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-control-phase-form)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-control-next-phase-form) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name "phase"))
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "phase_1"))))
           :in-theory
           (union-theories '(ts-control-phase-is-the-two-named-registers
                             ts-control-prior-phase-value-is-independent-of-inputs
                             ts-control-next-phase-form ts-control-eval-phase-fields
                             ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-control-clock-after-a-live-lookup-is-sum
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 3 nil before))
             (and (equal (svex-eval (ts-control-phase-form) after) 4)
                  (equal (svex-eval (ts-probability-contact 0 "CE" nil) before) 1))))
  :hints (("Goal" :use (ts-control-next-phase-is-observed-at-the-next-clock
                        (:instance ts-control-lookup-advances-to-sum (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-control-lookup-enables-probability-rom (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-row-eval-of-integer (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(ts-control-check 3 t (ts-row-fitted-state-form "core_busy") 0 ts-control-lookup-keeps-idle-core)

(local (defthmd ts-control-core-busy-is-its-register
  (equal (ts-control-core-busy-form)
         (svex-call 'concat (list 1 (svex-var (s14-public-register-key "core_busy")) 0)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-control-core-busy-form)
                                               (:e s14-public-register-key) (:e svex-var)
                                               (:e svex-call) (:e equal))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-control-busy-key-is-not-an-input-parameter
  (not (svex-env-boundp (s14-public-register-key "core_busy") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))))))

(defthmd ts-control-next-core-busy-comes-from-the-clocked-register
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-control-core-busy-form)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (4vec-concat 1
                    (svex-eval (ts-row-fitted-state-form "core_busy") (ts-row-edge-env rst rx prior)) 0)))
  :hints (("Goal"
           :use (ts-control-busy-key-is-not-an-input-parameter
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "core_busy"))
                 (:instance ts-row-eval-constant-width-concat
                            (width 1) (low (svex-var (s14-public-register-key "core_busy"))) (high 0)
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory
           (union-theories '(ts-control-core-busy-is-its-register
                             ts-probability-variable-is-its-environment-binding
                             ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                             svex-env-lookup-of-append (:e s14-public-register-key)
                             ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth)
                             ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal) (:e svar-p) (:e svar-fix))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-control-live-lookup-enables-the-following-mass-store
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx)
                  (ts-control-live-phase-p 3 t before)
                  (equal (svex-eval (ts-control-cancel-form) after) 0))
             (and (equal (svex-eval (ts-probability-contact 0 "CE" nil) before) 1)
                  (ts-control-live-phase-p 4 t after)
                  (equal (svex-eval (ts-sampler-store-mass-form) after) 1)
                  (equal (svex-eval (ts-sampler-store-score-form) after) 0))))
  :hints (("Goal"
           :use (ts-control-clock-after-a-live-lookup-is-sum
                 ts-control-next-core-busy-comes-from-the-clocked-register
                 (:instance ts-control-lookup-keeps-idle-core (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-control-sum-selects-the-mass-write
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
                 (:instance ts-control-sum-with-idle-core-does-not-write-a-score
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-control-live-phase-p ts-row-eval-of-integer
                                        (:e 4vec-concat) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defun ts-control-row-updates ()
  (list (cons (s14-public-register-key "row") (ts-row-fitted-state-form "row"))
        (cons (s14-public-register-key '("sampler" . "row_0"))
              (ts-row-fitted-state-form '("sampler" . "row_0")))))

(defun ts-control-next-row-form ()
  (svex-compose (ts-sampler-current-row-form) (ts-control-row-updates)))

(ts-control-check 3 nil (ts-control-next-row-form) (ts-sampler-current-row-form) ts-control-lookup-preserves-the-row)

(local (defthmd ts-control-row-register-inventory
  (let* ((outer (s14-public-register-key "row"))
         (inner (s14-public-register-key '("sampler" . "row_0")))
         (params (caddr (ts-machine-tables))))
    (and (equal (svex-vars (ts-sampler-current-row-form)) (list outer inner))
         (not (svex-env-boundp outer params))
         (not (svex-env-boundp inner params))
         (equal (svex-lookup outer (ts-control-row-updates)) (ts-row-fitted-state-form "row"))
         (equal (svex-lookup inner (ts-control-row-updates)) (ts-row-fitted-state-form '("sampler" . "row_0")))
         (svex-lookup outer (ts-control-row-updates))
         (svex-lookup inner (ts-control-row-updates))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-sampler-current-row-form) (:e svex-vars)
                                               (:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e ts-control-row-updates) (:e ts-row-fitted-state-form)
                                               (:e svex-env-boundp) (:e svex-lookup)
                                               (:e cons) (:e car) (:e cdr) (:e equal))
                                             (theory 'minimal-theory))))))

(local (defthmd ts-control-two-row-registers-agree-after-the-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (computed (append (svex-alist-eval (ts-control-row-updates) before) before)))
    (implies (and (bitp rst) (bitp rx))
             (svex-envs-agree (svex-vars (ts-sampler-current-row-form)) after computed)))
  :hints (("Goal" :use (ts-control-row-register-inventory
                        (:instance ts-row-state-form-denotes-actual-observed-clock (name "row"))
                        (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "row_0"))))
           :in-theory
           (union-theories '(svex-envs-agree ts-row-edge-env s14-public-base-env
                             ts-row-lookup-of-binding svex-env-lookup-of-append svex-env-lookup-of-svex-alist-eval
                             svex-env-boundp-of-svex-alist-eval ts-row-state-after
                             (:e s14-public-register-key) car-cons cdr-cons mv-nth (:e mv-nth)
                             (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr))
                           (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-control-next-row-is-observed-at-the-next-clock
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-sampler-current-row-form)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-control-next-row-form) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-control-two-row-registers-agree-after-the-edge
                 (:instance svex-eval-when-envs-agree
                            (x (ts-sampler-current-row-form))
                            (env1 (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                            (env2 (append (svex-alist-eval (ts-control-row-updates) (ts-row-edge-env rst rx prior))
                                          (ts-row-edge-env rst rx prior)))))
           :in-theory (union-theories '(ts-control-next-row-form svex-eval-of-svex-compose)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-control-fixed-exp-word-fits-the-row
  (implies (unsigned-byte-p 32 index)
           (unsigned-byte-p 31 (if (< index 4096) (nth index (exp-words)) 0)))
  :hints (("Goal" :use ((:instance ts-probability-low-address-is-a-legal-table-index (d index))
                        (:instance s14-exp-legal-model-word (i index)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (loghead exp-words nth))))))

; The next clock uses this very row and lookup result. The remaining
; caller conditions here are the live window and the preceding score binding.
(defthmd ts-control-live-lookup-writes-its-score-mass-on-the-next-clock
  (let* ((before (ts-row-edge-env rst rx prior))
         (store-env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (index (logtail 8 (loghead 40 (- best score))))
         (mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 3 t before)
                  (equal (svex-eval (ts-control-cancel-form) store-env) 0)
                  (unsigned-byte-p 9 row) (equal (svex-eval (ts-sampler-current-row-form) before) row)
                  (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                  (<= (logext 40 score) (logext 40 best))
                  (equal (svex-eval (ts-probability-difference-var) before) index)
                  (member-equal plane '(0 1)))
             (and (ts-sampler-mass-store-selected-p store-env)
                  (equal (svex-eval (ts-sampler-current-row-form) store-env) row)
                  (equal (svex-eval (ts-row-port-enable-form plane t) store-env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) store-env) (* 32 row))
                  (equal (svex-eval (ts-sampler-write-data-form plane) store-env)
                         (if (eql plane 0) mass 0)))))
  :hints (("Goal"
           :use (ts-control-live-lookup-enables-the-following-mass-store
                 ts-control-next-row-is-observed-at-the-next-clock
                 (:instance ts-control-lookup-preserves-the-row (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-probability-computed-index-fits-the-register (difference (- best score)))
                 (:instance ts-control-fixed-exp-word-fits-the-row (index (logtail 8 (loghead 40 (- best score)))))
                 ts-fitted-probability-lookup-is-the-mass-at-the-fitted-difference
                 ts-fitted-probability-lookup-returns-the-signed-score-mass
                 (:instance ts-sampler-selected-mass-store-uses-both-physical-ports
                            (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
           :in-theory (union-theories '(ts-control-live-phase-p ts-sampler-mass-store-selected-p
                                        (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-control-live-read-enables-both-banks-at-its-current-row
  (implies (and (or (equal phase 1) (equal phase 8)) (ts-control-live-phase-p phase nil env)
                (unsigned-byte-p 9 row) (equal (svex-eval (ts-sampler-current-row-form) env) row))
           (and (equal (svex-eval (ts-row-port-enable-form 0 nil) env) 1)
                (equal (svex-eval (ts-row-port-enable-form 1 nil) env) 1)
                (equal (svex-eval (ts-row-port-base-form 0 nil) env) (* 32 row))
                (equal (svex-eval (ts-row-port-base-form 1 nil) env) (* 32 row))))
  :hints (("Goal"
           :use (ts-control-score-read-enables-low-bank ts-control-score-read-enables-high-bank
                 ts-control-mass-read-enables-low-bank ts-control-mass-read-enables-high-bank
                 (:instance ts-sampler-current-row-is-the-fitted-read-address (plane 0))
                 (:instance ts-sampler-current-row-is-the-fitted-read-address (plane 1)))
           :cases ((equal phase 1))
           :in-theory (union-theories '(ts-row-eval-of-integer member-equal (:e member-equal)
                                        (:e integerp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
