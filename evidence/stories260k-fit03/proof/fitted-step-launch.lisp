(in-package "SV")
(include-book "fitted-serial-protocol"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

; Validate STEP acceptance and its ten fitted core-register updates.

(defun ts-launch-step-form ()
  (let ((length (ts-settings-port 8 "length")))
    (ts-settings-binary-and
      (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 4))
            (svex-call '=== (list (ts-settings-port 8 "opcode") 1))
            (svex-call '=== (list (ts-settings-port 8 "low_byte") 0))
            (svex-call '=== (list (ts-settings-port 8 "high_byte") 0))
            (svex-call '=== (list (ts-control-core-busy-form) 0)) (svex-call '=== (list (ts-control-phase-form) 0))
            (svex-call 'bitnot (list (svex-call '=== (list length 0)))) (svex-call '< (list length 129))))))
(defun ts-launch-word (width name nextp)
  (s14-public-limit-term width (if nextp (ts-row-fitted-state-form name) (svex-var (s14-public-register-key name)))))
(defun ts-launch-output (field)
  (case field
    (:layer (ts-launch-word 3 '("core" . "ell") t))
    (:inner (ts-launch-word 3 '("core" . "kk") t))
    (:position (ts-launch-word 7 "tape_addr" t))
    (:limit (ts-launch-word 7 '("core" . "last_q") t))
    (otherwise (ts-head-clock-next-field field))))
(defun ts-launch-expected (field)
  (case field
    (:busy 1) (:fault (ts-head-clock-field :fault)) (:position (ts-launch-word 7 "cached" nil))
    (:limit (s14-public-limit-term 7 (svex-call '+ (list (ts-settings-port 8 "length") -1))))
    (otherwise 0)))
(defun ts-launch-guard (form)
  (ts-packet-model-clock-guard (svex-call '?* (list (ts-launch-step-form) form 0))))
(defun ts-launch-cache-guard (term)
  (ts-launch-guard (ts-product-clock-guarded '(7) (list (ts-launch-word 7 "cached" nil)) term)))
(defun ts-launch-check-field (field name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((guard (if (eq field :position) 'ts-launch-cache-guard 'ts-launch-guard))
       (l (if (eq field :position) (ts-launch-cache-guard (ts-launch-output field)) (ts-launch-guard (ts-launch-output field))))
       (r (if (eq field :position) (ts-launch-cache-guard (ts-launch-expected field)) (ts-launch-guard (ts-launch-expected field))))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
    (value `(defthmd ,name
       (equal (svex-eval (,guard (ts-launch-output ,field)) env)
              (svex-eval (,guard (ts-launch-expected ,field)) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
               (lhs (,guard (ts-launch-output ,field))) (rhs (,guard (ts-launch-expected ,field))) (masks nil) (proof ',pf)))
                :in-theory (union-theories '((:e ,guard) (:e ts-launch-output) (:e ts-launch-expected)
                         (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                         ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-launch-check-field :busy 'ts-launch-accepted-step-loads-the-fitted-busy state))
(make-event (ts-launch-check-field :pc 'ts-launch-accepted-step-loads-the-fitted-pc state))
(make-event (ts-launch-check-field :age 'ts-launch-accepted-step-loads-the-fitted-age state))
(make-event (ts-launch-check-field :row 'ts-launch-accepted-step-loads-the-fitted-row state))
(make-event (ts-launch-check-field :column 'ts-launch-accepted-step-loads-the-fitted-column state))
(make-event (ts-launch-check-field :layer 'ts-launch-accepted-step-loads-the-fitted-layer state))
(make-event (ts-launch-check-field :inner 'ts-launch-accepted-step-loads-the-fitted-inner state))
(make-event (ts-launch-check-field :position 'ts-launch-accepted-step-loads-the-fitted-position state))
(make-event (ts-launch-check-field :limit 'ts-launch-accepted-step-loads-the-fitted-limit state))
(make-event (ts-launch-check-field :fault 'ts-launch-accepted-step-loads-the-fitted-fault state))

; Exclude any other launch from idle and check the idle-fault invariant.

(defun ts-launch-idle-guard (term)
  (ts-packet-model-clock-guard
    (svex-call '?* (list (svex-call '=== (list (ts-control-core-busy-form) 0)) term 0))))
(defun ts-launch-idle-next-busy () (ts-launch-idle-guard (ts-launch-output :busy)))
(defun ts-launch-request-bit () (svex-call '?* (list (ts-launch-step-form) 1 0)))
(defun ts-launch-idle-expected-busy () (ts-launch-idle-guard (ts-launch-request-bit)))
(defmacro ts-launch-verify (name left right)
  `(make-event
    (b* ((l ,left) (r ,right) (pf (s14-public-proof-for-difference (s14-public-bit-difference l r) nil)))
      (value (list 'defthmd ',name '(equal (svex-eval ,left env) (svex-eval ,right env))
         :hints (list (list "Goal" :use (list (list :instance 's14-public-verified-outputs-agree
                      '(lhs ,left) '(rhs ,right) '(masks nil) (list 'proof (list 'quote pf))))
             :in-theory '(union-theories '((:e ,(car left)) (:e ,(car right))
                 (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                 ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
             :do-not ''(preprocess) :do-not-induct t)))))))
(ts-launch-verify ts-launch-an-idle-fitted-core-becomes-busy-only-for-the-accepted-step
                  (ts-launch-idle-next-busy) (ts-launch-idle-expected-busy))
(defun ts-launch-idle-fault-property (nextp)
  (let ((busy (if nextp (ts-launch-output :busy) (ts-control-core-busy-form)))
        (fault (if nextp (ts-launch-output :fault) (ts-head-clock-field :fault))))
    (svex-call 'bitor (list (svex-call 'bitnot (list (svex-call '=== (list busy 0))))
                            (svex-call '=== (list fault 0))))))
(defun ts-launch-idle-fault-obligation ()
  (svex-call '?* (list (ts-launch-idle-fault-property nil) (ts-launch-idle-fault-property t) -1)))
(defun ts-launch-true () -1)
(ts-launch-verify ts-launch-an-idle-core-remains-fault-free-across-the-fitted-clock
                  (ts-launch-idle-fault-obligation) (ts-launch-true))

; Give the launch test its numerical packet and received-byte meaning.

(defun ts-launch-packet-p (row byte regs)
  (and (equal (nth 0 row) 1) (integerp byte) (equal (nth 2 row) 0) (equal byte (nth 4 regs))
       (equal (nth 0 regs) 4) (equal (nth 1 regs) 1) (equal (nth 2 regs) 0) (equal (nth 3 regs) 0)
       (equal (nth 3 row) 0) (equal (nth 4 row) 0)
       (not (equal (nth 5 regs) 0)) (< (nth 5 regs) 129)))
(defund ts-launch-physical-accepts-p (env)
  (and (ts-settings-valid-frame-end-p env)
       (equal (svex-eval (ts-settings-port 5 "rx_index") env) 4)
       (equal (svex-eval (ts-settings-port 8 "opcode") env) 1)
       (equal (svex-eval (ts-settings-port 8 "low_byte") env) 0)
       (equal (svex-eval (ts-settings-port 8 "high_byte") env) 0)
       (equal (svex-eval (ts-control-core-busy-form) env) 0)
       (equal (svex-eval (ts-control-phase-form) env) 0)
       (not (equal (svex-eval (ts-settings-port 8 "length") env) 0))
       (< (svex-eval (ts-settings-port 8 "length") env) 129)))
(defthmd ts-launch-compare-integer-length-with-context
  (implies (integerp (svex-eval term env))
     (equal (svex-eval (svex-call '< (list term 129)) env) (if (< (svex-eval term env) 129) -1 0)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-< bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p)
                               ((tau-system))) :do-not-induct t)))
(defthmd ts-launch-nonzero-length-test
  (equal (svex-eval (svex-call 'bitnot (list (svex-call '=== (list term 0)))) env)
         (if (equal (svex-eval term env) 0) 0 -1))
  :hints (("Goal" :use ((:instance ts-settings-not-on-a-boolean (a (svex-call '=== (list term 0))))
                        (:instance ts-head-clock-eval-constant-test (form term) (n 0)))
           :in-theory (union-theories '((:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-the-executable-packet-test-describes-the-fitted-start-condition
  (implies (ts-settings-fields-defined-p env)
       (equal (svex-eval (ts-launch-step-form) env) (if (ts-launch-physical-accepts-p env) -1 0)))
  :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 4))
            (svex-call '=== (list (ts-settings-port 8 "opcode") 1))
            (svex-call '=== (list (ts-settings-port 8 "low_byte") 0))
            (svex-call '=== (list (ts-settings-port 8 "high_byte") 0))
            (svex-call '=== (list (ts-control-core-busy-form) 0)) (svex-call '=== (list (ts-control-phase-form) 0))
            (svex-call 'bitnot (list (svex-call '=== (list (ts-settings-port 8 "length") 0)))) (svex-call '< (list (ts-settings-port 8 "length") 129))))))
           :in-theory (union-theories '(ts-launch-step-form ts-launch-physical-accepts-p
           ts-settings-logical-and-on-booleans ts-settings-bools-p ts-settings-all-true-p ts-settings-valid-byte-is-the-parser-test
           ts-head-clock-eval-constant-test ts-launch-nonzero-length-test ts-launch-compare-integer-length-with-context
           ts-settings-fields-defined-p ts-settings-raw-fields ts-product-clock-defined-operands-p unsigned-byte-p integer-range-p
           car-cons cdr-cons endp (:e natp) (:e integerp) (:e member-equal) (:e consp) (:e endp) (:e car) (:e cdr) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-reference-receiver-and-parser-decide-when-to-start
  (let* ((env (ts-row-edge-env rst rx prior)) (rec (s14-fitted-receiver-view prior)))
    (implies (and (bitp rst) (s14-rxp rec))
       (iff (ts-launch-physical-accepts-p env)
            (ts-launch-packet-p (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode rec)) (ts-packet-model-state nil env)))))
  :hints (("Goal" :cases ((equal rst 0) (equal (nth 6 (s14-fitted-receiver-view prior)) 1))
       :use (ts-rng-reset-contact-is-the-qualified-service-pin ts-uart-released-inputs-are-the-real-receiver-valid-bit-and-byte
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(5 "rx_index")) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "opcode")) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "low_byte")) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "high_byte")) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "checksum")) (env (ts-row-edge-env rst rx prior)))
            (:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length")) (env (ts-row-edge-env rst rx prior))))
       :in-theory (union-theories '(ts-launch-packet-p ts-launch-physical-accepts-p ts-settings-valid-frame-end-p
              ts-packet-control-row ts-packet-model-state ts-parser-register-forms (:e ts-parser-register-fields) svexlist-eval
              ts-uart-reference-byte-is-present-on-the-valid-clock s14-rxp s14-rx-widths bitp unsigned-byte-p integer-range-p
              nth endp car-cons cdr-cons (:e member-equal) (:e zp) (:e expt) (:e binary-+) (:e natp) (:e integerp)
              (:e consp) (:e endp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
              :do-not '(preprocess) :do-not-induct t)))

; Preserve the fault invariant and interpret the fitted seven-bit cache count.

(defthmd ts-launch-or-with-nonzero-busy-and-zero-fault
  (equal (svex-eval (svex-call 'bitor (list (svex-call 'bitnot (list (svex-call '=== (list busy 0))))
                                            (svex-call '=== (list fault 0)))) env)
    (if (and (equal (svex-eval busy env) 0) (not (equal (svex-eval fault env) 0))) 0 -1))
  :hints (("Goal" :use ((:instance ts-settings-or-on-booleans
                       (a (svex-call 'bitnot (list (svex-call '=== (list busy 0))))) (b (svex-call '=== (list fault 0)))))
            :in-theory (union-theories '(ts-launch-nonzero-length-test ts-head-clock-eval-constant-test (:e integerp) (:e member-equal) (:e equal))
                        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-or-with-not-idle-is-the-idle-fault-property
  (equal (svex-eval (ts-launch-idle-fault-property nextp) env)
         (if (and (equal (svex-eval (if nextp (ts-launch-output :busy) (ts-control-core-busy-form)) env) 0)
                  (not (equal (svex-eval (if nextp (ts-launch-output :fault) (ts-head-clock-field :fault)) env) 0))) 0 -1))
  :hints (("Goal" :in-theory (union-theories '(ts-launch-idle-fault-property ts-launch-or-with-nonzero-busy-and-zero-fault ts-launch-nonzero-length-test
                   ts-head-clock-eval-constant-test (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess) :do-not-induct t)))
(defund ts-launch-idle-fault-free-p (env)
  (implies (equal (svex-eval (ts-control-core-busy-form) env) 0) (equal (svex-eval (ts-head-clock-field :fault) env) 0)))
(defthmd ts-launch-idle-fault-invariant-is-preserved-physically
  (let* ((env (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-launch-idle-fault-free-p env)) (ts-launch-idle-fault-free-p after)))
  :hints (("Goal" :use ((:instance ts-launch-an-idle-core-remains-fault-free-across-the-fitted-clock (env (ts-row-edge-env rst rx prior)))
                       (:instance ts-head-clock-next-field-is-observed-at-the-next-clock (field :busy))
                       (:instance ts-head-clock-next-field-is-observed-at-the-next-clock (field :fault)))
           :in-theory (union-theories '(ts-launch-idle-fault-obligation ts-launch-true ts-launch-output ts-launch-idle-fault-free-p
                       ts-head-clock-eval-boolean-mux ts-launch-or-with-not-idle-is-the-idle-fault-property
                       ts-head-clock-field ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-launch-cache-update-form ()
  (svex-call '?* (list (ts-settings-cancel) 0 (svex-call '?* (list (ts-settings-commit)
                  (s14-public-limit-term 7 (ts-settings-port 8 "length")) (ts-launch-word 7 "cached" nil))))))
(defun ts-launch-typed-cache-guard (term)
  (ts-packet-model-clock-guard (ts-product-clock-guarded '(7) (list (ts-launch-word 7 "cached" nil)) term)))
(defun ts-launch-next-cached () (ts-launch-typed-cache-guard (ts-launch-word 7 "cached" t)))
(defun ts-launch-source-cached () (ts-launch-typed-cache-guard (ts-launch-cache-update-form)))
(ts-launch-verify ts-launch-cache-prefix-changes-only-on-reset-clear-and-commit
                  (ts-launch-next-cached) (ts-launch-source-cached))
(defun ts-launch-next-cache (action length cached)
  (cond ((member-eq action '(:clear :reset)) 0) ((eq action :commit) (loghead 7 length)) (t cached)))
(defthmd ts-launch-cache-slice-is-seven-low-bits
  (implies (integerp (svex-eval term env))
           (equal (svex-eval (s14-public-limit-term 7 term) env) (loghead 7 (svex-eval term env))))
  :hints (("Goal" :in-theory (e/d (s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                         4vec-concat 2vec 2vec-p 2vec->val 4vec 4vec-p) (svex-eval loghead (tau-system)))
                        :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-typed-packet-supplies-the-decoder-and-tape-length
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env))
           (and (ts-settings-fields-defined-p env) (integerp (svex-eval (ts-settings-port 8 "length") env))))
  :hints (("Goal" :use (ts-parser-typed-state-and-interface-supply-the-decoder)
          :in-theory (union-theories '(ts-settings-fields-defined-p ts-settings-raw-fields ts-product-clock-defined-operands-p
                unsigned-byte-p integer-range-p endp car-cons cdr-cons (:e car) (:e cdr) (:e natp) (:e endp) (:e consp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-cache-counter-is-the-decoded-cache-update
  (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env)
                (unsigned-byte-p 7 (svex-eval (ts-launch-word 7 "cached" nil) env)))
           (equal (svex-eval (ts-launch-word 7 "cached" t) env)
                  (ts-launch-next-cache (car (ts-settings-pin-step env)) (svex-eval (ts-settings-port 8 "length") env)
                                        (svex-eval (ts-launch-word 7 "cached" nil) env))))
  :hints (("Goal" :use (ts-launch-cache-prefix-changes-only-on-reset-clear-and-commit
                ts-launch-typed-packet-supplies-the-decoder-and-tape-length ts-settings-cancel-matches-reset-or-an-accepted-clear
                ts-settings-commit-matches-the-last-uncanceled-crossing ts-settings-acceptance-excludes-reset-clear-and-commit)
        :in-theory (union-theories '(ts-launch-next-cached ts-launch-source-cached ts-launch-typed-cache-guard
                 ts-packet-model-typed-fields-enable-the-circuit-check ts-product-clock-defined-operands-select-the-term
                 ts-product-clock-defined-operands-p ts-launch-cache-update-form ts-settings-cancel-matches-reset-or-an-accepted-clear
                 ts-settings-commit-matches-the-last-uncanceled-crossing ts-head-clock-eval-boolean-mux ts-launch-cache-slice-is-seven-low-bits
                 ts-launch-next-cache ts-settings-pin-step ts-settings-decoded-kind ts-settings-canceled-p
                 ts-row-eval-of-integer car-cons cdr-cons (:e member-equal) (:e integerp) (:e natp)
                 (:e consp) (:e car) (:e cdr) (:e endp) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))

; Observe the cursor on the physical edge that follows the accepted packet.

(defun ts-launch-observe (field)
  (case field
    (:layer (ts-launch-word 3 '("core" . "ell") nil)) (:inner (ts-launch-word 3 '("core" . "kk") nil))
    (:position (ts-launch-word 7 "tape_addr" nil)) (:limit (ts-launch-word 7 '("core" . "last_q") nil))
    (otherwise (ts-head-clock-field field))))
(defthmd ts-launch-reading-a-counter-observes-the-preceding-write
  (implies (and (member-equal name '(("core" . "ell") ("core" . "kk") "tape_addr" ("core" . "last_q") "cached"))
                (member-equal width '(3 7)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-the-physical-cursor-observes-each-update
  (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx)) (equal (svex-eval (ts-launch-observe field) after) (svex-eval (ts-launch-output field) before))))
  :hints (("Goal" :use (ts-head-clock-next-field-is-observed-at-the-next-clock
              (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 3) (name '("core" . "ell")))
              (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 3) (name '("core" . "kk")))
              (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 7) (name "tape_addr"))
              (:instance ts-launch-reading-a-counter-observes-the-preceding-write (width 7) (name '("core" . "last_q"))))
           :in-theory (union-theories '(ts-launch-observe ts-launch-output (:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defun ts-launch-cursor (env)
  (list (svex-eval (ts-launch-observe :busy) env)
        (svex-eval (ts-launch-observe :fault) env)
        (svex-eval (ts-launch-observe :pc) env)
        (svex-eval (ts-launch-observe :age) env)
        (svex-eval (ts-launch-observe :layer) env)
        (svex-eval (ts-launch-observe :row) env)
        (svex-eval (ts-launch-observe :column) env)
        (svex-eval (ts-launch-observe :inner) env)
        (svex-eval (ts-launch-observe :position) env)
        (svex-eval (ts-launch-observe :limit) env)))
(defthmd ts-launch-last-position-is-length-minus-one
  (implies (integerp (svex-eval term env))
    (equal (svex-eval (s14-public-limit-term 7 (svex-call '+ (list term -1))) env)
           (loghead 7 (1- (svex-eval term env)))))
  :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-plus 4vec-concat
                                  2vec-p 2vec->val 2vec 4vec 4vec-p bitops::logapp-of-j-0)
                                 (loghead (tau-system))) :do-not-induct t)))
(defthmd ts-launch-accepted-step-establishes-all-ten-core-cursor-values
  (let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (cache (svex-eval (ts-launch-word 7 "cached" nil) before)) (length (svex-eval (ts-settings-port 8 "length") before)))
    (implies (and (bitp rst) (bitp rx) (ts-parser-registers-defined-p nil before) (ts-parser-interface-defined-p before)
                  (ts-launch-physical-accepts-p before) (unsigned-byte-p 7 cache))
             (equal (ts-launch-cursor after) (list 1 (svex-eval (ts-head-clock-field :fault) before) 0 0 0 0 0 0 cache (loghead 7 (1- length))))))
  :hints (("Goal" :use (
               (:instance ts-launch-accepted-step-loads-the-fitted-busy (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-fault (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-pc (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-age (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-layer (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-row (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-column (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-inner (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-position (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-accepted-step-loads-the-fitted-limit (env (ts-row-edge-env rst rx prior)))
               (:instance ts-launch-typed-packet-supplies-the-decoder-and-tape-length (env (ts-row-edge-env rst rx prior))))
      :in-theory (union-theories '(ts-launch-cursor ts-launch-the-physical-cursor-observes-each-update ts-launch-guard ts-launch-cache-guard
                    ts-packet-model-typed-fields-enable-the-circuit-check ts-launch-the-executable-packet-test-describes-the-fitted-start-condition
                    ts-head-clock-eval-boolean-mux ts-product-clock-defined-operands-select-the-term ts-product-clock-defined-operands-p
                    ts-launch-expected ts-launch-last-position-is-length-minus-one ts-row-eval-of-integer car-cons cdr-cons (:e member-equal)
                    (:e integerp) (:e natp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-idle-core-busy-bit-is-exactly-the-software-step-decision
  (let* ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (receiver (s14-fitted-receiver-view prior)) (packet (ts-packet-control-row rst rx before)))
    (implies (and (bitp rst) (bitp rx) (s14-rxp receiver) (ts-parser-registers-defined-p nil before)
                  (ts-parser-interface-defined-p before) (equal (svex-eval (ts-control-core-busy-form) before) 0))
       (equal (svex-eval (ts-control-core-busy-form) after)
              (if (ts-launch-packet-p packet (nth 6 (s14-rx-decode receiver)) (ts-packet-model-state nil before)) 1 0))))
  :hints (("Goal" :use ((:instance ts-launch-an-idle-fitted-core-becomes-busy-only-for-the-accepted-step (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-launch-typed-packet-supplies-the-decoder-and-tape-length (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-clock-next-field-is-observed-at-the-next-clock (field :busy))
                        ts-launch-reference-receiver-and-parser-decide-when-to-start)
            :in-theory (union-theories '(ts-launch-idle-next-busy ts-launch-idle-expected-busy ts-launch-idle-guard ts-launch-request-bit
                  ts-packet-model-typed-fields-enable-the-circuit-check ts-launch-the-executable-packet-test-describes-the-fitted-start-condition
                  ts-head-clock-eval-boolean-mux ts-head-clock-eval-constant-test ts-launch-output ts-head-clock-field
                  ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t)))

; Start cache tracking at real reset and update it from the packet history.

(defun ts-launch-cache-and-fault () (list (ts-launch-word 7 "cached" nil) (ts-head-clock-field :fault)))
(defund ts-launch-reset-words (first-rx rst rx)
  (svexlist-mono-eval (ts-launch-cache-and-fault) (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))))
(defthmd ts-launch-fitted-reset-clears-the-cache-count-and-fault
  (implies (and (bitp first-rx) (bitp rst) (bitp rx)) (equal (ts-launch-reset-words first-rx rst rx) '(0 0)))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e ts-launch-reset-words)) (theory 'minimal-theory)))))
(defthmd ts-launch-every-prior-state-resets-to-an-empty-cache-and-a-fault-free-core
  (let ((first (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx)))))
    (implies (and (bitp first-rx) (bitp rst) (bitp rx))
       (and (equal (svex-eval (ts-launch-word 7 "cached" nil) first) 0) (ts-launch-idle-fault-free-p first))))
  :hints (("Goal" :use (ts-launch-fitted-reset-clears-the-cache-count-and-fault
              (:instance ts-settings-minimum-after-reset-bounds-arbitrary-prior-state (rx first-rx))
              (:instance ts-settings-next-pin-environment-preserves-the-reset-bound
                  (lower (ts-settings-minimum-after-reset first-rx)) (actual (ts-row-state-after prior (list 0 first-rx))))
              (:instance ts-packet-model-known-word-list-survives-refinement (forms (ts-launch-cache-and-fault))
                 (lower (ts-row-edge-env rst rx (ts-settings-minimum-after-reset first-rx))) (actual (ts-row-edge-env rst rx (ts-row-state-after prior (list 0 first-rx))))))
     :in-theory (union-theories '(ts-launch-reset-words ts-launch-cache-and-fault ts-launch-idle-fault-free-p svexlist-eval
                  car-cons cdr-cons (:e integer-listp) (:e endp) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-tape-length-is-the-independent-parsers-sixth-register
  (equal (svex-eval (ts-settings-port 8 "length") env) (nth 5 (ts-packet-model-state nil env)))
  :hints (("Goal" :use ((:instance ts-parser-read-registers-at-the-fitted-decoder-ports (field '(8 "length"))))
           :in-theory (union-theories '(ts-packet-model-state ts-parser-register-forms (:e ts-parser-register-fields)
               svexlist-eval nth endp car-cons cdr-cons (:e member-equal) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-cache-update-fits-its-seven-bit-register
  (implies (unsigned-byte-p 7 cached) (unsigned-byte-p 7 (ts-launch-next-cache action length cached)))
  :hints (("Goal" :in-theory (e/d (ts-launch-next-cache) (loghead)) :do-not-induct t)))
(defund ts-launch-agreement (pins prior receiver regs transmitter cached)
  (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)))
    (and (ts-link-agreement-p pins prior receiver regs transmitter)
         (ts-launch-idle-fault-free-p env) (unsigned-byte-p 7 cached)
         (equal cached (svex-eval (ts-launch-word 7 "cached" nil) env)))))
(defun ts-launch-cache-after-packet (packet receiver regs cached)
  (ts-launch-next-cache (car (ts-packet-command-step packet (nth 6 receiver) regs)) (nth 5 regs) cached))
(defthmd ts-launch-decoded-command-drives-the-cache-register-on-the-real-edge
  (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior p)))
         (packet (ts-link-packet-row (ts-link-core-row rst rx env) transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
       (equal (svex-eval (ts-launch-word 7 "cached" nil) after) (ts-launch-cache-after-packet packet receiver regs cached))))
  :hints (("Goal" :use (ts-link-core-and-registers-satisfy-the-clock-hypotheses
             (:instance ts-launch-cache-counter-is-the-decoded-cache-update (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
             (:instance ts-uart-reference-receiver-supplies-the-parser-step (rst (caar pins)) (rx (cadar pins)))
             (:instance ts-packet-model-registers-classify-the-reference-byte (rst (caar pins)) (rx (cadar pins)) (env (ts-row-edge-env (caar pins) (cadar pins) prior))
                        (receiver (s14-rx-decode (s14-fitted-receiver-view prior))))
             (:instance ts-launch-reading-a-counter-observes-the-preceding-write (name "cached") (width 7)
                        (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
             (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
      :expand ((ts-link-core-history-p pins prior))
      :in-theory (union-theories '(ts-launch-agreement ts-link-agreement-p ts-launch-cache-after-packet
               ts-launch-tape-length-is-the-independent-parsers-sixth-register ts-link-three-core-controls-and-transmitter-supply-the-command-row
               endp (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Prove the cursor and cache obligations for every accepted STEP on a history.

(defun ts-launch-edge-matches-p (packet receiver regs cached before after)
  (let ((step (ts-launch-packet-p packet (nth 6 receiver) regs)))
    (and (implies (equal (svex-eval (ts-control-core-busy-form) before) 0)
                  (equal (svex-eval (ts-control-core-busy-form) after) (if step 1 0)))
         (implies step (equal (ts-launch-cursor after)
                              (list 1 0 0 0 0 0 0 0 cached (loghead 7 (1- (nth 5 regs))))))
         (equal (svex-eval (ts-launch-word 7 "cached" nil) after)
                (ts-launch-cache-after-packet packet receiver regs cached)))))
(defthmd ts-launch-the-decoded-step-enters-the-first-model-instruction
  (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env (caadr pins) (cadadr pins) (ts-row-state-after prior p)))
         (packet (ts-link-packet-row (ts-link-core-row rst rx before) transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
             (ts-launch-edge-matches-p packet receiver regs cached before after)))
  :hints (("Goal" :use (ts-link-core-and-registers-satisfy-the-clock-hypotheses
                ts-launch-decoded-command-drives-the-cache-register-on-the-real-edge
                (:instance ts-launch-accepted-step-establishes-all-ten-core-cursor-values (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
                (:instance ts-launch-idle-core-busy-bit-is-exactly-the-software-step-decision (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
                (:instance ts-launch-reference-receiver-and-parser-decide-when-to-start (rst (caar pins)) (rx (cadar pins)))
                (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
       :expand ((ts-link-core-history-p pins prior))
       :in-theory (union-theories '(ts-launch-agreement ts-link-agreement-p ts-launch-edge-matches-p ts-launch-physical-accepts-p
                  ts-launch-idle-fault-free-p ts-launch-tape-length-is-the-independent-parsers-sixth-register
                  ts-link-three-core-controls-and-transmitter-supply-the-command-row endp)
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-cache-and-idle-fault-agreement-persist
  (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior))
         (row (ts-link-core-row (car p) (cadr p) env)) (packet (ts-link-packet-row row transmitter))
         (next (ts-link-software-state-after row receiver regs transmitter)))
    (implies (and (consp pins) (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
       (ts-launch-agreement (cdr pins) (ts-row-state-after prior p) (car next) (cadr next) (caddr next)
                            (ts-launch-cache-after-packet packet receiver regs cached))))
  :hints (("Goal" :use (ts-link-software-step-matches-the-fitted-wire-and-next-state
                    ts-launch-decoded-command-drives-the-cache-register-on-the-real-edge
                    (:instance ts-launch-idle-fault-invariant-is-preserved-physically (rst (caar pins)) (rx (cadar pins))
                               (next-rst (caadr pins)) (next-rx (cadadr pins)))
                    (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins))))
           :expand ((ts-link-core-history-p pins prior))
           :in-theory (union-theories '(ts-launch-agreement ts-launch-cache-after-packet ts-launch-cache-update-fits-its-seven-bit-register endp)
                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-launch-history-matches-p (pins prior receiver regs transmitter cached)
  (if (endp pins) t
    (let* ((p (car pins)) (rst (car p)) (rx (cadr p)) (env (ts-row-edge-env rst rx prior))
           (row (ts-link-core-row rst rx env)) (packet (ts-link-packet-row row transmitter))
           (actual (ts-row-state-after prior p)) (after (ts-row-edge-env (caadr pins) (cadadr pins) actual))
           (next (ts-link-software-state-after row receiver regs transmitter)))
      (and (ts-launch-edge-matches-p packet receiver regs cached env after)
           (ts-launch-history-matches-p (cdr pins) actual (car next) (cadr next) (caddr next)
                                        (ts-launch-cache-after-packet packet receiver regs cached))))))
(defun ts-launch-history-induction (pins prior receiver regs transmitter cached)
  (if (endp pins) (list prior receiver regs transmitter cached)
    (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior))
           (row (ts-link-core-row (car p) (cadr p) env)) (packet (ts-link-packet-row row transmitter))
           (next (ts-link-software-state-after row receiver regs transmitter)))
       (ts-launch-history-induction (cdr pins) (ts-row-state-after prior p) (car next) (cadr next) (caddr next)
                                   (ts-launch-cache-after-packet packet receiver regs cached)))))
(defthmd ts-launch-physical-and-model-entries-match-through-the-whole-history
  (implies (and (ts-link-core-history-p pins prior) (ts-launch-agreement pins prior receiver regs transmitter cached))
           (ts-launch-history-matches-p pins prior receiver regs transmitter cached))
  :hints (("Goal" :induct (ts-launch-history-induction pins prior receiver regs transmitter cached)
     :in-theory (union-theories '((:induction ts-launch-history-induction) ts-launch-history-matches-p ts-link-core-history-p endp)
                  (theory 'minimal-theory)) :do-not '(preprocess))
    ("Subgoal *1/2" :use (ts-launch-the-decoded-step-enters-the-first-model-instruction ts-launch-cache-and-idle-fault-agreement-persist))))
(defthmd ts-launch-every-decoded-step-starts-at-the-cache-boundary-after-reset
  (let ((start (ts-row-state-after powerup (list 0 first-rx))))
    (implies (and (bitp first-rx) (ts-link-core-history-p pins start))
             (ts-launch-history-matches-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)) 0)))
  :hints (("Goal" :cases ((consp pins)) :use ((:instance ts-launch-physical-and-model-entries-match-through-the-whole-history
                          (prior (ts-row-state-after powerup (list 0 first-rx))) (receiver (acl2::tp-rx-reset))
                          (regs '(0 0 0 0 0 0 0)) (transmitter '((0 0 0 0 0 0) (0 0 1023 0))) (cached 0))
                   (:instance ts-link-reset-establishes-joint-receiver-parser-and-transmitter-agreement (prior powerup))
                   (:instance ts-launch-every-prior-state-resets-to-an-empty-cache-and-a-fault-free-core
                           (prior powerup) (rst (caar pins)) (rx (cadar pins))))
            :expand ((ts-link-core-history-p pins (ts-row-state-after powerup (list 0 first-rx))))
            :in-theory (union-theories '(ts-launch-agreement ts-launch-history-matches-p (:e unsigned-byte-p) endp (:e endp) (:e consp))
                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-launch-configured-first-clock-establishes-the-step-entry-contract
  (let ((start (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
    (implies (and (acl2::s14-pu-row-p row) (ts-link-core-history-p pins start))
             (ts-launch-history-matches-p pins start (acl2::tp-rx-reset) '(0 0 0 0 0 0 0) '((0 0 0 0 0 0) (0 0 1023 0)) 0)))
  :hints (("Goal" :use ((:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first))
                        (:instance ts-launch-every-decoded-step-starts-at-the-cache-boundary-after-reset
                                    (powerup (ts-machine-cold powerup)) (first-rx (cadddr row))))
             :in-theory (union-theories '(ts-configured-first-rise acl2::s14-pu-row-p ts-row-state-after car-cons cdr-cons
                    mv-nth (:e mv-nth)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
