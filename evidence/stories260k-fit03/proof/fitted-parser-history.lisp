(in-package "SV")
(include-book "fitted-settings-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-reset"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Bound arbitrary register contents by evaluating the fitted circuit from unknown state.

(defund ts-settings-minimum-after-reset (rx)
  (b* (((mv low &) (ts-machine-minimum nil 0 0 rx)) ((mv high &) (ts-machine-minimum low 1 0 rx))) high))
(defthmd ts-settings-minimum-after-reset-bounds-arbitrary-prior-state
  (svex-env-<<= (ts-settings-minimum-after-reset rx) (ts-row-state-after prior (list 0 rx)))
  :hints (("Goal" :use ((:instance ts-machine-minimum-is-sound (lower nil) (level 0) (reset 0))
                        (:instance ts-machine-minimum-is-sound (prior (mv-nth 0 (ts-machine-half-clock prior 0 0 rx)))
                                   (lower (mv-nth 0 (ts-machine-minimum nil 0 0 rx))) (level 1) (reset 0)))
           :in-theory (union-theories '(ts-settings-minimum-after-reset ts-machine-rise ts-row-state-after svex-env-<<=-empty
                                       mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd ts-settings-next-pin-environment-preserves-the-reset-bound
  (implies (svex-env-<<= lower actual)
           (svex-env-<<= (ts-row-edge-env rst rx lower) (ts-row-edge-env rst rx actual)))
  :hints (("Goal" :in-theory (union-theories '(ts-row-edge-env s14-public-base-env svex-env-<<=-of-append svex-env-<<=-of-cons
                                        4vec-<<=-self svex-env-<<=-refl) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-settings-lower-fields-defined-p (sizes forms env)
  (if (endp sizes) t
    (and (natp (car sizes)) (unsigned-byte-p (car sizes) (svex-mono-eval (car forms) env))
         (ts-settings-lower-fields-defined-p (cdr sizes) (cdr forms) env))))
(defthmd ts-settings-a-known-lower-value-is-the-real-field
  (implies (and (svex-env-<<= lower actual) (integerp (svex-mono-eval form lower)))
           (equal (svex-eval form actual) (svex-mono-eval form lower)))
  :hints (("Goal" :use ((:instance 4vec-<<=-2vec (n (svex-mono-eval form lower)) (n1 (svex-eval form actual)))
                        (:instance svex-mono-eval-monotonic (x form) (env1 lower) (env2 actual))
                        (:instance svex-eval-gte-mono-eval (x form) (env actual))
                        (:instance 4vec-<<=-transitive-2 (a (svex-mono-eval form lower)) (b (svex-mono-eval form actual))
                                  (c (svex-eval form actual))))
           :in-theory (union-theories '(4vec-<<=-2vec 2vec-p 4vec-equiv 4vec->upper 4vec->lower ifix acl2::lifix 4vec-fix-of-4vec
                              4vec-p-when-integerp return-type-of-svex-eval.val (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-settings-defined-lower-fields-type-all-actual-operands
  (implies (and (svex-env-<<= lower actual) (ts-settings-lower-fields-defined-p sizes forms lower))
           (ts-product-clock-defined-operands-p sizes forms actual))
  :hints (("Goal" :induct (ts-settings-lower-fields-defined-p sizes forms lower)
           :in-theory (union-theories '((:induction ts-settings-lower-fields-defined-p) ts-settings-lower-fields-defined-p
                             ts-product-clock-defined-operands-p ts-settings-a-known-lower-value-is-the-real-field
                             unsigned-byte-p integer-range-p endp) (theory 'minimal-theory)))))
(defund ts-settings-reset-inputs-defined-p (first-rx rst rx)
  (ts-settings-lower-fields-defined-p '(1 1 1 1 4 9 5 8 8 8 8 8 8) (ts-settings-raw-fields)
                                      (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))))

(defthmd ts-settings-the-minimum-establishes-defined-decoder-inputs
  (implies (and (bitp first-rx) (bitp rst) (bitp rx)) (ts-settings-reset-inputs-defined-p first-rx rst rx))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e ts-settings-reset-inputs-defined-p)) (theory 'minimal-theory)))))

; Check the next seven parser registers against the fields used by the fitted service.

(defun ts-parser-register-fields ()
  '((5 "rx_index") (8 "opcode") (8 "low_byte") (8 "high_byte") (8 "checksum") (8 "length") (14 "wait_clocks")))
(defun ts-parser-register-forms (fields nextp)
  (if (endp fields) nil
    (cons (s14-public-limit-term (caar fields)
            (if nextp (ts-row-fitted-state-form (cadar fields)) (svex-var (s14-public-register-key (cadar fields)))))
          (ts-parser-register-forms (cdr fields) nextp))))
(defun ts-parser-interface-forms ()
  (list (ts-row-pre-contact-term "reset_n") (ts-row-pre-contact-term "rx_valid") (ts-row-pre-contact-term "sending")
        (ts-control-core-busy-form) (ts-control-phase-form) (ts-settings-commit-row-field) (ts-settings-port 8 "rx_byte")))
(defun ts-parser-state-sized (nextp)
  (ts-product-clock-guard-defined '(5 8 8 8 8 8 14) (ts-parser-register-forms (ts-parser-register-fields) nextp)))
(defun ts-parser-interface-sized ()
  (ts-product-clock-guard-defined '(1 1 1 1 4 9 8) (ts-parser-interface-forms)))
(defun ts-parser-any-undefined-next-field ()
  (svex-call '?* (list (ts-parser-interface-sized)
    (svex-call '?* (list (ts-parser-state-sized nil) (svex-call 'bitnot (list (ts-parser-state-sized t))) 0)) 0)))
(make-event
 (b* ((lhs (ts-parser-any-undefined-next-field)) (rhs 0)
      (diff (s14-public-bit-difference lhs rhs)) (pf (s14-public-proof-for-difference diff nil)))
   (value `(defthmd ts-parser-fitted-clock-keeps-every-parser-register-defined
             (equal (svex-eval (ts-parser-any-undefined-next-field) env) 0)
             :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (ts-parser-any-undefined-next-field))
                                              (rhs 0) (masks nil) (proof ',pf)))
                       :in-theory (union-theories '((:e ts-parser-any-undefined-next-field)
                                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                      (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
                                      ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
                       :do-not '(preprocess) :do-not-induct t))))))

; Interpret each checked field as a binary value of its physical width.

(local (defthmd ts-parser-comparison-of-bounded-integers
 (implies (and (4vec-p val) (member-equal w '(1 4 5 8 9 14)))
 (iff (equal (4vec-bitand (4vec-bitnot (4vec-< val 0)) (4vec-< val (expt 2 w))) -1)
      (unsigned-byte-p w val)))
 :hints (("Goal" :cases ((integerp val)) :in-theory (union-theories '(4vec-< 4vec-p 4vec->upper 4vec->lower
     2vec->val 2vec-p bool->vec 4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand
     unsigned-byte-p integer-range-p member-equal) (current-theory 's14-public-unsigned-check)) :do-not-induct t))))
(defthmd ts-parser-symbolic-test-is-the-unsigned-type
 (implies (member-equal w '(1 4 5 8 9 14))
  (iff (equal (svex-eval (s14-public-unsigned-check w term) env) -1)
       (unsigned-byte-p w (svex-eval term env))))
 :hints (("Goal" :use ((:instance ts-parser-comparison-of-bounded-integers (val (svex-eval term env))))
     :in-theory (set-difference-theories (union-theories '(s14-public-unsigned-check svex-eval svexlist-eval svex-apply) (current-theory 's14-public-unsigned-check)) '(4vec-< 4vec-bitand 4vec-bitnot)) :do-not-induct t)))
(defthmd ts-parser-sizing-test-reports-the-actual-field-width
  (implies (member-equal w '(1 4 5 8 9 14))
           (equal (svex-eval (ts-head-clock-sized w term) env) (if (unsigned-byte-p w (svex-eval term env)) -1 0)))
  :hints (("Goal" :use (ts-parser-symbolic-test-is-the-unsigned-type)
           :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test (:e integerp) (:e equal)) (theory 'minimal-theory)))))
(defun ts-parser-width-list-p (sizes)
  (if (endp sizes) t (and (member-equal (car sizes) '(1 4 5 8 9 14)) (ts-parser-width-list-p (cdr sizes)))))
(defthmd ts-parser-every-field-is-defined-exactly-when-the-test-passes
  (implies (ts-parser-width-list-p sizes)
           (equal (svex-eval (ts-product-clock-guard-defined sizes forms) env)
                  (if (ts-product-clock-defined-operands-p sizes forms env) -1 0)))
  :hints (("Goal" :induct (ts-product-clock-guard-defined sizes forms)
           :in-theory (union-theories '((:induction ts-product-clock-guard-defined) ts-product-clock-defined-operands-p
                              ts-product-clock-guard-defined ts-parser-width-list-p ts-parser-sizing-test-reports-the-actual-field-width
                              ts-head-clock-eval-boolean-and ts-row-eval-of-integer member-equal endp
                              (:e natp) (:e member-equal) (:e integerp) (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))
(defund ts-parser-registers-defined-p (nextp env)
  (ts-product-clock-defined-operands-p '(5 8 8 8 8 8 14) (ts-parser-register-forms (ts-parser-register-fields) nextp) env))
(defund ts-parser-interface-defined-p (env)
  (ts-product-clock-defined-operands-p '(1 1 1 1 4 9 8) (ts-parser-interface-forms) env))
(defthmd ts-parser-clocking-typed-fields-supplies-typed-updates
  (implies (and (ts-parser-interface-defined-p env) (ts-parser-registers-defined-p nil env))
           (ts-parser-registers-defined-p t env))
  :hints (("Goal" :use (ts-parser-fitted-clock-keeps-every-parser-register-defined)
           :in-theory (union-theories '(ts-parser-any-undefined-next-field ts-parser-state-sized ts-parser-interface-sized
                           ts-parser-every-field-is-defined-exactly-when-the-test-passes ts-head-clock-eval-boolean-mux
                           ts-settings-not-on-a-boolean ts-parser-interface-defined-p ts-parser-registers-defined-p
                           ts-row-eval-of-integer (:e ts-parser-width-list-p) (:e member-equal) (:e equal) (:e integerp))
                          (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Carry the seven physical register writes to the following clock.

(defthmd ts-parser-a-register-value-is-carried-to-the-following-clock
  (let* ((name (cadr field)) (width (car field))
         (read (s14-public-limit-term width (svex-var (s14-public-register-key name))))
         (written (s14-public-limit-term width (ts-row-fitted-state-form name))))
    (implies (and (member-equal field (ts-parser-register-fields)) (bitp rst) (bitp rx))
             (equal (svex-eval read (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                    (svex-eval written (ts-row-edge-env rst rx prior)))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (cadr field))))
           :in-theory (union-theories '(ts-parser-register-fields s14-public-limit-term ts-row-eval-constant-width-concat
                           ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
                           ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append
                           ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                           (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                           (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr))
                         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-parser-physical-edge-preserves-all-seven-register-types
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-parser-interface-defined-p before) (ts-parser-registers-defined-p nil before))
             (ts-parser-registers-defined-p nil after)))
  :hints (("Goal" :use ((:instance ts-parser-clocking-typed-fields-supplies-typed-updates (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(5 "rx_index")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "opcode")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "low_byte")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "high_byte")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "checksum")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(8 "length")))
                         (:instance ts-parser-a-register-value-is-carried-to-the-following-clock (field '(14 "wait_clocks"))))
           :in-theory (union-theories '(ts-parser-registers-defined-p ts-parser-register-fields ts-parser-register-forms
                             ts-product-clock-defined-operands-p (:e ts-parser-register-fields) (:e member-equal)
                             endp car-cons cdr-cons (:e endp) (:e consp) (:e car) (:e cdr) (:e natp) (:e equal))
                            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Identify the fitted decoder ports and prove that reset initializes every parser register.

(defthmd ts-parser-read-registers-at-the-fitted-decoder-ports
  (implies (member-equal field '((5 "rx_index") (8 "opcode") (8 "low_byte") (8 "high_byte") (8 "checksum") (8 "length")))
           (equal (svex-eval (ts-settings-port (car field) (cadr field)) env)
                  (svex-eval (s14-public-limit-term (car field) (svex-var (s14-public-register-key (cadr field)))) env)))
  :hints (("Goal" :use ((:instance svex-rewrite-top-correct (x (ts-settings-port (car field) (cadr field))))
                        (:instance svex-rewrite-top-correct (x (s14-public-limit-term (car field) (svex-var (s14-public-register-key (cadr field)))))))
           :in-theory (union-theories '(member-equal (:e ts-settings-port) (:e s14-public-limit-term) (:e svex-var)
                         (:e s14-public-register-key) (:e svex-rewrite-top) (:e consp) (:e car) (:e cdr) (:e equal))
                         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-parser-typed-state-and-interface-supply-the-decoder
  (implies (and (ts-parser-interface-defined-p env) (ts-parser-registers-defined-p nil env))
           (ts-product-clock-defined-operands-p '(1 1 1 1 4 9 5 8 8 8 8 8 8) (ts-settings-raw-fields) env))
  :hints (("Goal" :use ((:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(5 "rx_index")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "opcode")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "low_byte")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "high_byte")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "checksum")))
                       (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length"))))
           :in-theory (union-theories '(ts-parser-registers-defined-p ts-parser-interface-defined-p ts-parser-interface-forms
                       ts-parser-register-forms ts-settings-raw-fields ts-product-clock-defined-operands-p
                       (:e ts-parser-register-fields) (:e member-equal) endp car-cons cdr-cons (:e car) (:e cdr)
                       (:e natp) (:e equal) (:e endp) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-parser-reset-initializes-the-seven-registers
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
           (ts-parser-registers-defined-p nil (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))))
  :hints (("Goal" :use ((:instance ts-settings-minimum-after-reset-bounds-arbitrary-prior-state (rx first-rx))
                        (:instance ts-settings-next-pin-environment-preserves-the-reset-bound
                                   (lower (ts-settings-minimum-after-reset first-rx)) (actual (ts-row-state-after prior (list 0 first-rx))))
                        (:instance ts-settings-defined-lower-fields-type-all-actual-operands
                          (sizes '(5 8 8 8 8 8 14)) (forms (ts-parser-register-forms (ts-parser-register-fields) nil))
                          (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx)))
                          (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
           :in-theory (union-theories '(ts-parser-registers-defined-p bitp (:e ts-settings-lower-fields-defined-p)
                            (:e ts-parser-register-forms) (:e ts-parser-register-fields) (:e ts-settings-minimum-after-reset)
                            (:e ts-row-edge-env) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Induct over every parser clock from arbitrary modeled pre-reset state.

(defun ts-parser-interface-history-p (pins prior)
  (if (endp pins) t
    (and (bitp (caar pins)) (bitp (cadar pins))
         (ts-parser-interface-defined-p (ts-row-edge-env (caar pins) (cadar pins) prior))
         (ts-parser-interface-history-p (cdr pins) (ts-row-state-after prior (car pins))))))
(defthmd ts-parser-next-clock-starts-with-typed-registers
  (let* ((before (ts-row-edge-env (caar pins) (cadar pins) prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior (car pins)))))
    (implies (and (consp pins) (ts-parser-interface-history-p pins prior) (ts-parser-registers-defined-p nil before))
             (ts-parser-registers-defined-p nil after)))
  :hints (("Goal" :use ((:instance ts-parser-physical-edge-preserves-all-seven-register-types
                        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
                       (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
           :expand ((ts-parser-interface-history-p pins prior))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-parser-unbounded-history-keeps-the-fitted-decoder-defined
  (implies (and (ts-parser-interface-history-p pins prior)
                (ts-parser-registers-defined-p nil (ts-row-edge-env (caar pins) (cadar pins) prior)))
           (ts-settings-typed-pins-p pins prior))
  :hints (("Goal" :induct (ts-row-replay pins prior)
           :in-theory (union-theories '((:induction ts-row-replay) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use (ts-parser-next-clock-starts-with-typed-registers
                              (:instance ts-parser-typed-state-and-interface-supply-the-decoder
                                 (env (ts-row-edge-env (caar pins) (cadar pins) prior))))
           :expand ((ts-parser-interface-history-p pins prior) (ts-settings-typed-pins-p pins prior))
           :in-theory (union-theories '(ts-settings-fields-defined-p endp) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-settings-typed-pins-p pins prior))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))))
(defthmd ts-parser-reset-and-interface-history-determine-the-decoder-types
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-parser-interface-history-p pins start))
             (ts-settings-typed-pins-p pins start)))
  :hints (("Goal" :cases ((consp pins))
           :use ((:instance ts-parser-reset-initializes-the-seven-registers
                      (prior powerup) (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-parser-unbounded-history-keeps-the-fitted-decoder-defined
                      (prior (ts-row-state-after powerup (list 0 first-rx)))))
           :expand ((ts-parser-interface-history-p pins (ts-row-state-after powerup (list 0 first-rx)))
                    (ts-settings-typed-pins-p pins (ts-row-state-after powerup (list 0 first-rx))))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-parser-first-clock-after-reset-has-defined-decoder-inputs
  (implies (and (bitp first-rx) (bitp rst) (bitp rx))
           (ts-settings-fields-defined-p (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))))
  :hints (("Goal" :use (ts-settings-the-minimum-establishes-defined-decoder-inputs
                        (:instance ts-settings-minimum-after-reset-bounds-arbitrary-prior-state (rx first-rx))
                        (:instance ts-settings-next-pin-environment-preserves-the-reset-bound
                                   (lower (ts-settings-minimum-after-reset first-rx))
                                   (actual (ts-row-state-after prior (list 0 first-rx))))
                        (:instance ts-settings-defined-lower-fields-type-all-actual-operands
                           (sizes '(1 1 1 1 4 9 5 8 8 8 8 8 8)) (forms (ts-settings-raw-fields))
                           (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx)))
                           (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
           :in-theory (union-theories '(ts-settings-reset-inputs-defined-p ts-settings-fields-defined-p)
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-parser-reset-and-inputs-supply-the-seed-history-for-the-tape-token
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
    (implies (and (bitp first-rx) (ts-parser-interface-history-p pins start)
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
  :hints (("Goal" :use (ts-settings-received-seed-bytes-determine-the-fitted-tape-token
                         (:instance ts-parser-reset-and-interface-history-determine-the-decoder-types
                           (pins (ts-rng-observed-history-to-draw before-frame clears head-pins mass-pins))))
           :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
