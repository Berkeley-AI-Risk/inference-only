(in-package "SV")
(include-book "fitted-settings-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Track how many bytes of the old four-valued pending register can still matter.

(defun ts-settings-next-needed (need) (if (zp need) 0 (1- need)))
(defund ts-settings-lane-agrees-p (need lane model)
  (and (unsigned-byte-p 5 need) (<= need 16) (unsigned-byte-p 128 lane) (unsigned-byte-p 128 model)
       (equal (logtail (* 8 need) lane) (logtail (* 8 need) model))))

(fgl::def-fgl-thm ts-settings-a-byte-replaces-eight-previously-unknown-bits
  (implies (and (ts-settings-lane-agrees-p need lane model) (unsigned-byte-p 8 byte))
           (ts-settings-lane-agrees-p (ts-settings-next-needed need)
                                      (ts-settings-lane-shift lane byte) (ts-settings-lane-shift model byte)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-settings-lane-agrees-p ts-settings-next-needed ts-settings-lane-shift))))

(fgl::def-fgl-thm ts-settings-a-fresh-lane-can-start-with-any-128-bits
  (implies (unsigned-byte-p 128 lane) (ts-settings-lane-agrees-p 16 lane 0))
  :rule-classes nil :hints (("Goal" :in-theory (enable ts-settings-lane-agrees-p))))

(defund ts-settings-payload-agrees-p (need pending model)
  (and (4vec-p pending) (ts-settings-lane-agrees-p need (4vec->upper pending) model)
       (ts-settings-lane-agrees-p need (4vec->lower pending) model)))

(defthmd ts-settings-starting-payload-agrees-with-the-empty-frame
  (ts-settings-payload-agrees-p 16 (svex-eval (ts-rng-pending-word) env) 0)
  :hints (("Goal" :use (ts-settings-pending-bits-are-width-limited
                         (:instance ts-settings-a-fresh-lane-can-start-with-any-128-bits
                                    (lane (4vec->upper (svex-eval (ts-rng-pending-word) env))))
                         (:instance ts-settings-a-fresh-lane-can-start-with-any-128-bits
                                    (lane (4vec->lower (svex-eval (ts-rng-pending-word) env)))))
           :in-theory (union-theories '(ts-settings-payload-agrees-p return-type-of-svex-eval.val) (theory 'minimal-theory)))))

(defthmd ts-settings-shifting-known-model-data-is-the-lane-update
  (implies (and (integerp model) (integerp byte))
           (equal (ts-settings-shift-byte model byte) (ts-settings-lane-shift model byte)))
  :hints (("Goal" :use ((:instance ts-settings-shifting-a-known-byte-updates-both-four-valued-lanes (pending model)))
           :in-theory (union-theories '(4vec->upper 4vec->lower 4vec 4vec-p ifix acl2::lifix
                                        ts-settings-lane-shift (:type-prescription logapp) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-settings-capturing-a-byte-preserves-agreement-with-the-assembled-payload
  (implies (and (ts-settings-payload-agrees-p need pending model) (unsigned-byte-p 8 byte))
           (ts-settings-payload-agrees-p (ts-settings-next-needed need)
             (ts-settings-shift-byte pending byte) (ts-settings-shift-byte model byte)))
  :hints (("Goal" :use ((:instance ts-settings-a-byte-replaces-eight-previously-unknown-bits (lane (4vec->upper pending)))
                         (:instance ts-settings-a-byte-replaces-eight-previously-unknown-bits (lane (4vec->lower pending))))
           :in-theory (union-theories '(ts-settings-payload-agrees-p ts-settings-lane-agrees-p ts-settings-shift-produces-a-vector
                                        ts-settings-known-byte-advances-both-lanes ts-settings-shifting-known-model-data-is-the-lane-update
                                        unsigned-byte-p integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthm ts-settings-a-complete-payload-is-the-assembled-integer
  (implies (ts-settings-payload-agrees-p 0 pending model) (and (equal pending model) (unsigned-byte-p 128 model)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x pending)))
           :in-theory (union-theories '(ts-settings-payload-agrees-p ts-settings-lane-agrees-p 4vec-fix-of-4vec
                                        bitops::logtail-of-0-i ifix acl2::lifix 4vec
                                        unsigned-byte-p integer-range-p (:e expt) (:e binary-*) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Bound the next parser slot by the fitted byte capture at this edge.

(defun ts-settings-next-index () (s14-public-limit-term 5 (ts-row-fitted-state-form "rx_index")))
(defun ts-settings-next-opcode () (s14-public-limit-term 8 (ts-row-fitted-state-form "opcode")))
(defun ts-settings-slot-progress (index opcode)
  (let ((in-frame (ts-settings-binary-and
                   (list (svex-call '=== (list opcode 3)) (svex-call '< (list 3 index)) (svex-call '< (list index 20))))))
    (svex-call '?* (list in-frame (svex-call 'b- (list index 3)) 0))))
(defun ts-settings-current-progress-form () (ts-settings-slot-progress (ts-settings-port 5 "rx_index") (ts-settings-port 8 "opcode")))
(defun ts-settings-next-progress-form () (ts-settings-slot-progress (ts-settings-next-index) (ts-settings-next-opcode)))
(defun ts-settings-capacity-form ()
  (svex-call '+ (list (ts-settings-current-progress-form) (svex-call '?* (list (ts-settings-capture-test) 1 0)))))
(defun ts-settings-unearned-progress ()
  (svex-call '< (list (ts-settings-capacity-form) (ts-settings-next-progress-form))))
(defun ts-settings-progress-guard (form)
  (ts-product-clock-guarded '(5 8) (list (ts-settings-next-index) (ts-settings-next-opcode)) (ts-settings-defined form)))
(make-event
 (b* ((lhs (ts-settings-progress-guard (ts-settings-unearned-progress))) (rhs 0)
      (diff (s14-public-bit-difference lhs rhs)) (pf (s14-public-proof-for-difference diff nil)))
   (value `(defthmd ts-settings-fitted-parser-cannot-advance-seed-slots-without-receiving-bytes
             (equal (svex-eval (ts-settings-progress-guard (ts-settings-unearned-progress)) env) 0)
             :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                              (lhs (ts-settings-progress-guard (ts-settings-unearned-progress)))
                                              (rhs 0) (masks nil) (proof ',pf)))
                       :in-theory (union-theories '((:e ts-settings-progress-guard) (:e ts-settings-unearned-progress)
                                                    (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                                    (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
                                                    ts-row-eval-of-integer (:e integerp) (:e equal))
                                                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))

; Identify index and opcode at the following clock with their fitted register updates.

(defun ts-settings-index-register () (s14-public-limit-term 5 (svex-var (s14-public-register-key "rx_index"))))
(defthmd ts-settings-index-register-is-the-observed-port
  (equal (svex-eval (ts-settings-port 5 "rx_index") env) (svex-eval (ts-settings-index-register) env))
  :hints (("Goal" :use ((:instance svex-rewrite-top-correct (x (ts-settings-port 5 "rx_index")))
                       (:instance svex-rewrite-top-correct (x (ts-settings-index-register))))
           :in-theory (union-theories '((:e ts-settings-port) (:e ts-settings-index-register) (:e svex-rewrite-top) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess))))
(defthmd ts-settings-index-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key "rx_index") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-settings-index-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-settings-index-register)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-settings-next-index) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-settings-index-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "rx_index")))
           :in-theory (union-theories '(ts-settings-index-register ts-settings-next-index
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))

                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-settings-opcode-register () (s14-public-limit-term 8 (svex-var (s14-public-register-key "opcode"))))
(defthmd ts-settings-opcode-register-is-the-observed-port
  (equal (svex-eval (ts-settings-port 8 "opcode") env) (svex-eval (ts-settings-opcode-register) env))
  :hints (("Goal" :use ((:instance svex-rewrite-top-correct (x (ts-settings-port 8 "opcode")))
                       (:instance svex-rewrite-top-correct (x (ts-settings-opcode-register))))
           :in-theory (union-theories '((:e ts-settings-port) (:e ts-settings-opcode-register) (:e svex-rewrite-top) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess))))
(defthmd ts-settings-opcode-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key "opcode") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-settings-opcode-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-settings-opcode-register)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-settings-next-opcode) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-settings-opcode-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "opcode")))
           :in-theory (union-theories '(ts-settings-opcode-register ts-settings-next-opcode
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))

                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Interpret the fitted slot counter as progress toward sixteen received bytes.

(defthmd ts-settings-subtraction-on-known-operands
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call 'b- (list a b)) env)
                  (- (svex-eval a env) (svex-eval b env))))
  :hints (("Goal"
           :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4vec-minus acl2::binary-- acl2::binary-minus-for-gl 4vec-p-when-integerp 2vec-p 2vec->val 2vec 4vec ifix acl2::lifix
                                        4vec->upper 4vec->lower
                                        4veclist-fix 4veclist-nth-safe-of-cons 4vec-fix
                                        car-cons cdr-cons (:e consp) (:e fnsym-fix) (:e zp)
                                        (:e binary-+) (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund ts-settings-progress (index opcode)
  (if (and (integerp index) (equal opcode 3) (< 3 index) (< index 20)) (- index 3) 0))
(defthmd ts-settings-numerical-progress-of-parser-fields
  (implies (and (integerp (svex-eval index env)) (integerp (svex-eval opcode env)))
           (equal (svex-eval (ts-settings-slot-progress index opcode) env)
                  (ts-settings-progress (svex-eval index env) (svex-eval opcode env))))
  :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list opcode 3)) (svex-call '< (list 3 index)) (svex-call '< (list index 20)))))
                        (:instance ts-head-clock-eval-boolean-mux (test (ts-settings-binary-and (list (svex-call '=== (list opcode 3)) (svex-call '< (list 3 index)) (svex-call '< (list index 20)))))
                                   (yes (svex-call 'b- (list index 3))) (no 0)))
           :in-theory (union-theories '(ts-settings-slot-progress ts-settings-progress ts-settings-bools-p ts-settings-all-true-p
                                        ts-settings-subtraction-on-known-operands ts-cdf-known-comparison ts-head-clock-eval-constant-test
                                        ts-row-eval-of-integer endp car-cons cdr-cons (:e endp) (:e member-equal)
                                        (:e integerp) (:e car) (:e cdr) (:e unary--) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-settings-progress-is-between-zero-and-sixteen
  (and (natp (ts-settings-progress index opcode)) (<= (ts-settings-progress index opcode) 16))
  :hints (("Goal" :in-theory (enable ts-settings-progress natp))))
(defund ts-settings-edge-progress (env)
  (ts-settings-progress (svex-eval (ts-settings-port 5 "rx_index") env) (svex-eval (ts-settings-port 8 "opcode") env)))
(defthmd ts-settings-acceptance-requires-all-sixteen-slots
  (implies (equal (ts-settings-decoded-kind env) :set) (equal (ts-settings-edge-progress env) 16))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-decoded-kind ts-settings-accepted-p ts-settings-edge-progress
                                        ts-settings-progress (:e equal) (:e integerp) (:e <) (:e unary--) (:e binary-+)) (theory 'minimal-theory)))))

; Transfer the fitted bound to adjacent physical clocks.

(defthmd ts-settings-typed-fields-supply-the-two-parser-registers
  (implies (ts-settings-fields-defined-p env)
           (and (unsigned-byte-p 5 (svex-eval (ts-settings-port 5 "rx_index") env))
                (unsigned-byte-p 8 (svex-eval (ts-settings-port 8 "opcode") env))))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-fields-defined-p ts-product-clock-defined-operands-p
                  ts-settings-raw-fields endp car-cons cdr-cons (:e natp) (:e endp) (:e consp) (:e car) (:e cdr))
                  (theory 'minimal-theory)))))
(defthmd ts-settings-defined-progress-fields-enable-the-test
  (implies (and (ts-settings-fields-defined-p env)
                (unsigned-byte-p 5 (svex-eval (ts-settings-next-index) env))
                (unsigned-byte-p 8 (svex-eval (ts-settings-next-opcode) env)))
           (equal (svex-eval (ts-settings-progress-guard form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-product-clock-defined-operands-select-the-term
                     (sizes '(5 8)) (forms (list (ts-settings-next-index) (ts-settings-next-opcode)))
                     (body (ts-settings-defined form))))
           :in-theory (union-theories '(ts-settings-progress-guard ts-settings-typed-inputs-enable-the-comparison
                          ts-product-clock-defined-operands-p endp car-cons cdr-cons (:e natp) (:e endp)
                          (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd ts-settings-fitted-next-progress-is-bounded-by-capture
  (let ((next (ts-settings-progress (svex-eval (ts-settings-next-index) env) (svex-eval (ts-settings-next-opcode) env))))
    (implies (and (ts-settings-fields-defined-p env) (unsigned-byte-p 5 (svex-eval (ts-settings-next-index) env))
                  (unsigned-byte-p 8 (svex-eval (ts-settings-next-opcode) env)))
             (<= next (+ (ts-settings-edge-progress env) (if (ts-settings-captures-p env) 1 0)))))
  :hints (("Goal" :use (ts-settings-typed-fields-supply-the-two-parser-registers
                        ts-settings-fitted-parser-cannot-advance-seed-slots-without-receiving-bytes)
           :in-theory (union-theories '(ts-settings-defined-progress-fields-enable-the-test ts-settings-unearned-progress
                   ts-settings-capacity-form ts-settings-current-progress-form ts-settings-next-progress-form ts-settings-edge-progress
                   ts-settings-numerical-progress-of-parser-fields ts-settings-capture-test-decodes-the-seed-byte-slots
                   ts-mass-scan-fitted-binary-addition-on-known-operands ts-cdf-known-comparison ts-head-clock-eval-boolean-mux
                   ts-row-eval-of-integer ts-settings-progress unsigned-byte-p integer-range-p (:e expt)
                   (:e member-equal) (:e equal) (:e integerp) (:e unary--) (:e <) (:e binary-+)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-settings-two-edges-measure-the-fitted-progress
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-settings-fields-defined-p env) (ts-settings-fields-defined-p after))
             (<= (ts-settings-edge-progress after)
                 (+ (ts-settings-edge-progress env) (if (ts-settings-captures-p env) 1 0)))))
  :hints (("Goal" :use ((:instance ts-settings-typed-fields-supply-the-two-parser-registers
                         (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
                        (:instance ts-settings-fitted-next-progress-is-bounded-by-capture (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-settings-edge-progress ts-settings-index-register-is-the-observed-port
                                        ts-settings-opcode-register-is-the-observed-port ts-settings-index-observes-the-next-fitted-value
                                        ts-settings-opcode-observes-the-next-fitted-value) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; After reset the parser has earned zero payload slots.

(defun ts-settings-reset-index-form ()
  (svex-call '?* (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 0)) (ts-settings-next-index) 0)))
(make-event
 (b* ((lhs (ts-settings-reset-index-form)) (rhs 0)
      (diff (s14-public-bit-difference lhs rhs)) (pf (s14-public-proof-for-difference diff nil)))
   (value `(defthmd ts-settings-fitted-reset-initializes-the-index
             (equal (svex-eval (ts-settings-reset-index-form) env) 0)
             :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                              (lhs (ts-settings-reset-index-form))
                                              (rhs 0) (masks nil) (proof ',pf)))
                       :in-theory (union-theories '((:e ts-settings-reset-index-form)
                                                    (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                                    (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
                                                    ts-row-eval-of-integer (:e integerp) (:e equal))
                                                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))

(defthmd ts-settings-first-edge-after-reset-starts-at-zero-progress
  (let ((after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list 0 rx)))))
    (implies (bitp rx) (equal (ts-settings-edge-progress after) 0)))
  :hints (("Goal" :use ((:instance ts-settings-fitted-reset-initializes-the-index (env (ts-row-edge-env 0 rx prior)))
                         (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 0))
                         (:instance ts-settings-index-observes-the-next-fitted-value (rst 0)))
           :in-theory (union-theories '(ts-settings-edge-progress ts-settings-progress ts-settings-index-register-is-the-observed-port
                                        ts-settings-reset-index-form ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                        (:e member-equal) (:e equal) (:e integerp) (:e bitp) (:e <)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Induct over fitted parser clocks to rule out acceptance before a full seed is available.

(defun ts-settings-step-need (step need)
  (if (integerp (cadr step)) (ts-settings-next-needed need) need))
(defun ts-settings-valid-step-p (step need)
  (and (member-eq (car step) '(:hold :reset :clear :set :commit))
       (or (not (cadr step)) (unsigned-byte-p 8 (cadr step)))
       (or (not (eq (car step) :set)) (equal need 0))))
(defun ts-settings-valid-steps-p (steps need)
  (if (endp steps) t
    (and (ts-settings-valid-step-p (car steps) need)
         (ts-settings-valid-steps-p (cdr steps) (ts-settings-step-need (car steps) need)))))
(defund ts-settings-budget-p (need progress)
  (and (natp need) (<= (+ need progress) 16)))
(defthmd ts-settings-bounded-progress-authorizes-a-fully-defined-step
  (implies (and (ts-settings-fields-defined-p env) (ts-settings-budget-p need (ts-settings-edge-progress env)))
           (ts-settings-valid-step-p (ts-settings-pin-step env) need))
  :hints (("Goal" :use (ts-settings-acceptance-requires-all-sixteen-slots ts-settings-rx-byte-has-eight-bits)
           :in-theory (union-theories '(ts-settings-valid-step-p ts-settings-pin-step ts-settings-budget-p ts-settings-decoded-kind
                           natp car-cons cdr-cons (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-settings-receiving-a-byte-preserves-the-progress-budget
  (implies (and (ts-settings-budget-p need progress) (natp next) (<= next 16)
                (<= next (+ progress (if capture 1 0))))
           (ts-settings-budget-p (if capture (ts-settings-next-needed need) need) next))
  :hints (("Goal" :in-theory (enable ts-settings-budget-p ts-settings-next-needed natp zp))))
(defthmd ts-settings-pin-step-decreases-need-on-exactly-the-capture-edges
  (implies (ts-settings-fields-defined-p env)
           (equal (ts-settings-step-need (ts-settings-pin-step env) need)
                  (if (ts-settings-captures-p env) (ts-settings-next-needed need) need)))
  :hints (("Goal" :use (ts-settings-rx-byte-has-eight-bits)
           :in-theory (union-theories '(ts-settings-step-need ts-settings-pin-step unsigned-byte-p integer-range-p
                                        car-cons cdr-cons (:e expt) (:e integerp) (:e equal)) (theory 'minimal-theory)))))
(defthmd ts-settings-the-next-pin-state-has-enough-progress-budget
  (let* ((env (ts-row-edge-env (caar pins) (cadar pins) prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins)))))
    (implies (and (consp pins) (consp (cdr pins)) (ts-settings-typed-pins-p pins prior)
                  (ts-settings-budget-p need (ts-settings-edge-progress env)))
             (ts-settings-budget-p (ts-settings-step-need (ts-settings-pin-step env) need) (ts-settings-edge-progress after))))
  :hints (("Goal" :use ((:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
                        (:instance ts-settings-two-edges-measure-the-fitted-progress
                              (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
                        (:instance ts-settings-progress-is-between-zero-and-sixteen
                              (index (svex-eval (ts-settings-port 5 "rx_index") (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins)))))
                              (opcode (svex-eval (ts-settings-port 8 "opcode") (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins))))))
                        (:instance ts-settings-receiving-a-byte-preserves-the-progress-budget
                              (progress (ts-settings-edge-progress (ts-row-edge-env (caar pins) (cadar pins) prior)))
                              (next (ts-settings-edge-progress (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins)))))
                              (capture (ts-settings-captures-p (ts-row-edge-env (caar pins) (cadar pins) prior)))))
          :expand ((ts-settings-typed-pins-p pins prior) (ts-settings-typed-pins-p (cdr pins) (ts-row-state-after prior (car pins))))
          :in-theory (union-theories '(ts-settings-pin-step-decreases-need-on-exactly-the-capture-edges ts-settings-edge-progress
                                       endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-settings-budget-induction (pins prior need)
  (if (endp pins) (list prior need)
    (ts-settings-budget-induction (cdr pins) (ts-row-state-after prior (car pins))
      (ts-settings-step-need (ts-settings-pin-step (ts-row-edge-env (caar pins) (cadar pins) prior)) need))))
(defthmd ts-settings-no-inputs-yield-no-decoded-steps
  (implies (not (consp pins)) (equal (ts-settings-decoded-steps pins prior) nil))
  :hints (("Goal" :expand ((ts-settings-decoded-steps pins prior))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))))
(defthmd ts-settings-parser-progress-enforces-valid-seed-steps
  (implies (and (ts-settings-typed-pins-p pins prior)
                (ts-settings-budget-p need (ts-settings-edge-progress (ts-row-edge-env (caar pins) (cadar pins) prior))))
           (ts-settings-valid-steps-p (ts-settings-decoded-steps pins prior) need))
  :hints (("Goal" :induct (ts-settings-budget-induction pins prior need)
           :in-theory (union-theories '((:induction ts-settings-budget-induction) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :cases ((consp (cdr pins)))
           :use (ts-settings-the-next-pin-state-has-enough-progress-budget
                 (:instance ts-settings-bounded-progress-authorizes-a-fully-defined-step
                            (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
           :expand ((ts-settings-decoded-steps pins prior) (ts-settings-typed-pins-p pins prior))
           :in-theory (union-theories '(ts-settings-no-inputs-yield-no-decoded-steps ts-settings-valid-steps-p endp car-cons cdr-cons (:e consp) (:e endp)) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-settings-decoded-steps pins prior))
           :in-theory (union-theories '(ts-settings-no-inputs-yield-no-decoded-steps ts-settings-valid-steps-p endp (:e consp) (:e endp)) (theory 'minimal-theory)))))
(defthmd ts-settings-every-settings-accept-after-reset-has-received-a-full-seed
  (let ((start (ts-row-state-after prior (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-settings-typed-pins-p pins start))
             (ts-settings-valid-steps-p (ts-settings-decoded-steps pins start) 16)))
  :hints (("Goal" :use ((:instance ts-settings-parser-progress-enforces-valid-seed-steps (need 16)
                              (prior (ts-row-state-after prior (list 0 first-rx))))
                         (:instance ts-settings-first-edge-after-reset-starts-at-zero-progress
                              (rx first-rx) (next-rst (caar pins)) (next-rx (cadar pins))))
           :in-theory (union-theories '(ts-settings-budget-p (:e natp) (:e binary-+) (:e <)) (theory 'minimal-theory)))))

; Replay seed actions from the bytes with a zero-initialized software buffer.

(defun ts-settings-defined-actions-p (actions)
  (if (endp actions) t
    (and (ts-rng-defined-action-p (car actions)) (ts-settings-defined-actions-p (cdr actions)))))
(defthmd ts-settings-valid-steps-preserve-the-payload-relation
  (implies (and (ts-settings-valid-step-p step need) (ts-settings-payload-agrees-p need pending model))
           (and (equal (ts-settings-action step pending) (ts-settings-action step model))
                (ts-rng-defined-action-p (ts-settings-action step model))
                (ts-settings-payload-agrees-p (ts-settings-step-need step need)
                     (ts-settings-next-payload step pending) (ts-settings-next-payload step model))))
  :hints (("Goal" :use ((:instance ts-settings-a-complete-payload-is-the-assembled-integer)
                        (:instance ts-settings-capturing-a-byte-preserves-agreement-with-the-assembled-payload (byte (cadr step))))
           :in-theory (union-theories '(ts-settings-valid-step-p ts-settings-action ts-rng-defined-action-p
                                        ts-settings-step-need ts-settings-next-payload member-equal car-cons cdr-cons
                                        (:e integerp) (:e consp) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-settings-assemble-induction (steps need pending model)
  (if (endp steps) (list need pending model)
    (ts-settings-assemble-induction (cdr steps) (ts-settings-step-need (car steps) need)
         (ts-settings-next-payload (car steps) pending) (ts-settings-next-payload (car steps) model))))
(defthmd ts-settings-valid-histories-have-identical-defined-actions
  (implies (and (ts-settings-valid-steps-p steps need) (ts-settings-payload-agrees-p need pending model))
           (and (equal (ts-settings-actions steps pending) (ts-settings-actions steps model))
                (ts-settings-defined-actions-p (ts-settings-actions steps model))))
  :hints (("Goal" :induct (ts-settings-assemble-induction steps need pending model)
           :in-theory (union-theories '((:induction ts-settings-assemble-induction) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ((:instance ts-settings-valid-steps-preserve-the-payload-relation (step (car steps))))
           :expand ((ts-settings-valid-steps-p steps need) (ts-settings-actions steps pending) (ts-settings-actions steps model))
           :in-theory (union-theories '(ts-settings-defined-actions-p endp car-cons cdr-cons (:e consp) (:e endp)) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-settings-actions steps pending) (ts-settings-actions steps model))
           :in-theory (union-theories '(ts-settings-defined-actions-p endp (:e consp) (:e endp)) (theory 'minimal-theory)))))
(defthmd ts-settings-defined-physical-actions-qualify-the-pin-history
  (implies (and (ts-settings-typed-pins-p pins prior) (ts-settings-defined-actions-p (ts-rng-pin-actions pins prior)))
           (ts-rng-qualified-actions-p pins prior))
  :hints (("Goal" :induct (ts-rng-pin-actions pins prior)
           :in-theory (union-theories '((:induction ts-rng-pin-actions) ts-settings-typed-pins-p ts-settings-defined-actions-p
                                        ts-rng-pin-actions ts-rng-qualified-actions-p endp car-cons cdr-cons
                                        (:e consp) (:e endp)) (theory 'minimal-theory)))))
(defthmd ts-settings-reset-history-supplies-defined-actions-from-received-bytes
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (steps (ts-settings-decoded-steps pins start)))
    (implies (and (bitp first-rx) (ts-settings-typed-pins-p pins start))
             (and (equal (ts-rng-pin-actions pins start) (ts-settings-actions steps 0))
                  (ts-rng-qualified-actions-p pins start))))
  :hints (("Goal" :use ((:instance ts-settings-every-settings-accept-after-reset-has-received-a-full-seed (prior powerup))
                         (:instance ts-settings-starting-payload-agrees-with-the-empty-frame
                           (env (ts-rng-first-env pins (ts-row-state-after powerup (list 0 first-rx)) 1 1)))
                         (:instance ts-settings-valid-histories-have-identical-defined-actions
                           (steps (ts-settings-decoded-steps pins (ts-row-state-after powerup (list 0 first-rx))))
                           (need 16) (model 0)
                           (pending (svex-eval (ts-rng-pending-word) (ts-rng-first-env pins (ts-row-state-after powerup (list 0 first-rx)) 1 1))))
                         (:instance ts-settings-packet-history-determines-every-seed-action-and-payload
                           (prior (ts-row-state-after powerup (list 0 first-rx))) (next-rst 1) (next-rx 1)
                           (pending (svex-eval (ts-rng-pending-word) (ts-rng-first-env pins (ts-row-state-after powerup (list 0 first-rx)) 1 1))))
                         (:instance ts-settings-defined-physical-actions-qualify-the-pin-history (prior (ts-row-state-after powerup (list 0 first-rx)))))
           :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

; Use the parser-derived generator history at the physical tape write.

(defun ts-settings-replayed-generator (pins start)
  (cadr (ts-rng-replay-actions (ts-settings-actions (ts-settings-decoded-steps pins start) 0) '(1 0) '(1 0))))
(defthmd ts-settings-received-seed-bytes-determine-the-fitted-tape-token
  (let* ((start (ts-row-state-after powerup (list 0 first-rx)))
         (frame (ts-row-replay before-frame start))
         (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))
         (head-start (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins head-start))
         (mass-start (ts-head-arithmetic-slot-state 262144 head-pins head-start))
         (draw-start (ts-cdf-draw-entry clears head-pins frame mass-pins))
         (draw (ts-row-edge-env rst rx draw-start))
         (rotate (ts-row-edge-env rotate-rst rotate-rx (ts-row-state-after draw-start (list rst rx))))
         (product (ts-cdf-product-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx))
         (selection (ts-row-replay product-pins product))
         (cross (ts-head-arithmetic-slot-env 1023 cdf-pins selection))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (bitp first-rx) (ts-settings-typed-pins-p pins start)
                  (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins)) (ts-head-clock-uncanceled-window-p mass-pins mass-start 0)
                  (bitp rst) (bitp rx) (bitp rotate-rst) (bitp rotate-rx)
                  (equal (svex-eval (ts-control-cancel-form) draw) 0)
                  (equal (svex-eval (ts-control-cancel-form) rotate) 0)
                  (equal (len product-pins) 64) (ts-head-clock-uncanceled-window-p product-pins product 0)
                  (<= 1024 (len cdf-pins)) (ts-head-clock-uncanceled-window-p cdf-pins selection 0))
             (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) cross)
                         (car (acl2::ts-sample scores table (ts-settings-replayed-generator pins start)))))))
  :hints (("Goal" :use (ts-rng-fitted-tape-token-uses-the-replayed-seed-history
                         (:instance ts-settings-reset-history-supplies-defined-actions-from-received-bytes
                           (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
           :in-theory (union-theories '(ts-rng-from-default ts-settings-replayed-generator) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
