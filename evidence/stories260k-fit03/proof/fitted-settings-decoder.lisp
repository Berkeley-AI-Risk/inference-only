(in-package "SV")
(include-book "fitted-generator-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Read each parser field directly from the fitted contacts.

(defun ts-settings-port-bits (width i name)
  (if (zp width) nil
    (cons (ts-row-pre-contact-term (concatenate 'string name "[" (str::natstr i) "]"))
          (ts-settings-port-bits (1- width) (1+ i) name))))

(defun ts-settings-port (width name)
  (ts-row-pack-bits (ts-settings-port-bits width 0 name)))

; The sampler initializes its row at scan entry. Only CROSS uses that
; row to authorize a generator commit. It can still contain X while idle.
(defun ts-settings-commit-row-field ()
  (svex-call '?* (list (svex-call '=== (list (ts-control-phase-form) 9))
                       (ts-sampler-current-row-form) 0)))

(defun ts-settings-raw-fields ()
  (list (ts-row-pre-contact-term "reset_n") (ts-row-pre-contact-term "rx_valid")
        (ts-row-pre-contact-term "sending") (ts-control-core-busy-form) (ts-control-phase-form)
        (ts-settings-commit-row-field) (ts-settings-port 5 "rx_index") (ts-settings-port 8 "opcode")
        (ts-settings-port 8 "low_byte") (ts-settings-port 8 "high_byte") (ts-settings-port 8 "rx_byte")
        (ts-settings-port 8 "checksum") (ts-settings-port 8 "length")))

(defun ts-settings-binary-and (forms)
  (if (endp forms) -1 (svex-call 'bitand (list (car forms) (ts-settings-binary-and (cdr forms))))))

(defun ts-settings-valid-byte ()
  (ts-settings-binary-and (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "rx_valid") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "sending") 0))
                                (svex-call '=== (list (ts-settings-port 8 "rx_byte") (ts-settings-port 8 "checksum"))))))

(defun ts-settings-clear ()
  (ts-settings-binary-and
   (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 4))
         (svex-call '=== (list (ts-settings-port 8 "opcode") 2))
         (svex-call '=== (list (ts-settings-port 8 "low_byte") 0))
         (svex-call '=== (list (ts-settings-port 8 "high_byte") 0)))))

(defun ts-settings-authorized ()
  (ts-settings-binary-and
   (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 19))
         (svex-call '=== (list (ts-settings-port 8 "opcode") 3))
         (svex-call '=== (list (ts-settings-port 8 "low_byte") 2))
         (svex-call '=== (list (ts-settings-port 8 "length") 0))
         (svex-call '=== (list (ts-control-core-busy-form) 0))
         (svex-call '=== (list (ts-control-phase-form) 0)))))

(defun ts-settings-cancel ()
  (svex-call 'bitor (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 0)) (ts-settings-clear))))

(defun ts-settings-commit ()
  (ts-settings-binary-and (list (svex-call 'bitnot (list (ts-settings-cancel)))
                                (svex-call '=== (list (ts-control-phase-form) 9))
                                (svex-call '=== (list (ts-sampler-current-row-form) 511)))))

(defun ts-settings-defined (form)
  (ts-product-clock-guarded '(1 1 1 1 4 9 5 8 8 8 8 8 8) (ts-settings-raw-fields) form))

; Verify the decoder outputs against the fitted gates.

(defun ts-settings-observed-control (kind)
  (case kind (:set (ts-row-pre-contact-term "seed_write")) (:cancel (ts-control-cancel-form)) (otherwise (ts-cdf-commit-form))))

(defun ts-settings-expected-control (kind)
  (s14-public-limit-term 1 (case kind (:set (ts-settings-authorized)) (:cancel (ts-settings-cancel)) (otherwise (ts-settings-commit)))))

(defun ts-settings-check-output (kind theorem state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((actual (ts-settings-defined (ts-settings-observed-control kind)))
       (spec (ts-settings-defined (ts-settings-expected-control kind)))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference actual spec) nil)))
    (value `(defthmd ,theorem
              (equal (svex-eval (ts-settings-defined (ts-settings-observed-control ,kind)) env)
                     (svex-eval (ts-settings-defined (ts-settings-expected-control ,kind)) env))
              :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                               (lhs (ts-settings-defined (ts-settings-observed-control ,kind)))
                                               (rhs (ts-settings-defined (ts-settings-expected-control ,kind)))
                                               (masks nil) (proof ',pf)))
                        :in-theory (union-theories '((:e ts-settings-defined) (:e ts-settings-observed-control)
                                                     (:e ts-settings-expected-control) (:e s14-public-bit-difference)
                                                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                                     (:e integerp) ts-sampler-no-masks-allow-any-environment)
                                                   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(make-event (ts-settings-check-output :set 'ts-settings-fitted-acceptance-decoder state))
(make-event (ts-settings-check-output :cancel 'ts-settings-fitted-cancellation-decoder state))
(make-event (ts-settings-check-output :commit 'ts-settings-fitted-commit-decoder state))

(defun ts-settings-bools-p (forms env)
  (if (endp forms) t
    (and (member-equal (svex-eval (car forms) env) '(0 -1)) (ts-settings-bools-p (cdr forms) env))))

(defun ts-settings-all-true-p (forms env)
  (if (endp forms) t
    (and (equal (svex-eval (car forms) env) -1) (ts-settings-all-true-p (cdr forms) env))))

(defthmd ts-settings-logical-and-on-booleans
  (implies (ts-settings-bools-p forms env)
           (equal (svex-eval (ts-settings-binary-and forms) env) (if (ts-settings-all-true-p forms env) -1 0)))
  :hints (("Goal" :induct (ts-settings-binary-and forms)
           :in-theory (union-theories '(ts-settings-binary-and ts-settings-bools-p ts-settings-all-true-p
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer
                                        endp (:e member-equal) (:e equal) (:e integerp))
                                      (theory 'minimal-theory)))))

(defthmd ts-settings-compare-known-bytes
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call '=== (list a b)) env)
                  (if (equal (svex-eval a env) (svex-eval b env)) -1 0)))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply 4vec-=== 4vec-equiv bool->vec 2vec 4vec
                                        4veclist-fix 4veclist-nth-safe-of-cons 4vec-p-when-integerp 4vec-fix
                                        car-cons cdr-cons (:e zp) (:e consp) (:e fnsym-fix) (:e equal) (:e 2vec))
                                      (theory 'minimal-theory)))))

; Interpret the accepted byte, CLEAR and SETTINGS fields.

(defund ts-settings-fields-defined-p (env)
  (ts-product-clock-defined-operands-p '(1 1 1 1 4 9 5 8 8 8 8 8 8) (ts-settings-raw-fields) env))

(defund ts-settings-valid-frame-end-p (env) (and (equal (svex-eval (ts-row-pre-contact-term "reset_n") env) 1) (equal (svex-eval (ts-row-pre-contact-term "rx_valid") env) 1) (equal (svex-eval (ts-row-pre-contact-term "sending") env) 0) (equal (svex-eval (ts-settings-port 8 "rx_byte") env) (svex-eval (ts-settings-port 8 "checksum") env))))

(defund ts-settings-clear-p (env) (and (ts-settings-valid-frame-end-p env) (equal (svex-eval (ts-settings-port 5 "rx_index") env) 4) (equal (svex-eval (ts-settings-port 8 "opcode") env) 2) (equal (svex-eval (ts-settings-port 8 "low_byte") env) 0) (equal (svex-eval (ts-settings-port 8 "high_byte") env) 0)))

(defund ts-settings-accepted-p (env) (and (ts-settings-valid-frame-end-p env) (equal (svex-eval (ts-settings-port 5 "rx_index") env) 19) (equal (svex-eval (ts-settings-port 8 "opcode") env) 3) (equal (svex-eval (ts-settings-port 8 "low_byte") env) 2) (equal (svex-eval (ts-settings-port 8 "length") env) 0) (equal (svex-eval (ts-control-core-busy-form) env) 0) (equal (svex-eval (ts-control-phase-form) env) 0)))

(defthmd ts-settings-valid-byte-is-the-parser-test
  (implies (ts-settings-fields-defined-p env) (equal (svex-eval (ts-settings-valid-byte) env) (if (ts-settings-valid-frame-end-p env) -1 0)))
  :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "rx_valid") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "sending") 0))
                                (svex-call '=== (list (ts-settings-port 8 "rx_byte") (ts-settings-port 8 "checksum")))))))
           :in-theory (union-theories '(ts-settings-valid-byte ts-settings-valid-frame-end-p
                                        ts-settings-fields-defined-p ts-product-clock-defined-operands-p ts-settings-raw-fields
                                        ts-settings-logical-and-on-booleans ts-settings-bools-p ts-settings-all-true-p
                                        ts-settings-compare-known-bytes ts-head-clock-eval-constant-test
                                        unsigned-byte-p integer-range-p endp car-cons cdr-cons (:e member-equal)
                                        (:e endp) (:e natp) (:e expt) (:e consp) (:e car) (:e cdr) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-clear-is-the-parser-test
  (implies (ts-settings-fields-defined-p env) (equal (svex-eval (ts-settings-clear) env) (if (ts-settings-clear-p env) -1 0)))
  :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 4))
         (svex-call '=== (list (ts-settings-port 8 "opcode") 2))
         (svex-call '=== (list (ts-settings-port 8 "low_byte") 0))
         (svex-call '=== (list (ts-settings-port 8 "high_byte") 0))))))
           :in-theory (union-theories '(ts-settings-clear ts-settings-clear-p ts-settings-valid-byte-is-the-parser-test
                                        ts-settings-fields-defined-p ts-product-clock-defined-operands-p ts-settings-raw-fields
                                        ts-settings-logical-and-on-booleans ts-settings-bools-p ts-settings-all-true-p
                                        ts-settings-compare-known-bytes ts-head-clock-eval-constant-test
                                        unsigned-byte-p integer-range-p endp car-cons cdr-cons (:e member-equal)
                                        (:e endp) (:e natp) (:e expt) (:e consp) (:e car) (:e cdr) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-authorized-is-the-parser-test
  (implies (ts-settings-fields-defined-p env) (equal (svex-eval (ts-settings-authorized) env) (if (ts-settings-accepted-p env) -1 0)))
  :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (ts-settings-valid-byte) (svex-call '=== (list (ts-settings-port 5 "rx_index") 19))
         (svex-call '=== (list (ts-settings-port 8 "opcode") 3))
         (svex-call '=== (list (ts-settings-port 8 "low_byte") 2))
         (svex-call '=== (list (ts-settings-port 8 "length") 0))
         (svex-call '=== (list (ts-control-core-busy-form) 0))
         (svex-call '=== (list (ts-control-phase-form) 0))))))
           :in-theory (union-theories '(ts-settings-authorized ts-settings-accepted-p ts-settings-valid-byte-is-the-parser-test
                                        ts-settings-fields-defined-p ts-product-clock-defined-operands-p ts-settings-raw-fields
                                        ts-settings-logical-and-on-booleans ts-settings-bools-p ts-settings-all-true-p
                                        ts-settings-compare-known-bytes ts-head-clock-eval-constant-test
                                        unsigned-byte-p integer-range-p endp car-cons cdr-cons (:e member-equal)
                                        (:e endp) (:e natp) (:e expt) (:e consp) (:e car) (:e cdr) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Connect each fitted control bit to its numerical authorization test.

(defthmd ts-settings-or-on-booleans
  (implies (and (member-equal (svex-eval a env) '(0 -1)) (member-equal (svex-eval b env) '(0 -1)))
           (equal (svex-eval (svex-call 'bitor (list a b)) env)
                  (if (or (equal (svex-eval a env) -1) (equal (svex-eval b env) -1)) -1 0)))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4veclist-fix 4veclist-nth-safe-of-cons member-equal car-cons cdr-cons
                                        (:e 4vec-fix) (:e 4vec-bitor) (:e zp) (:e consp) (:e car)
                                        (:e cdr) (:e fnsym-fix) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defthmd ts-settings-not-on-a-boolean
  (implies (member-equal (svex-eval a env) '(0 -1))
           (equal (svex-eval (svex-call 'bitnot (list a)) env) (if (equal (svex-eval a env) -1) 0 -1)))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4veclist-fix 4veclist-nth-safe-of-cons member-equal car-cons cdr-cons
                                        (:e 4vec-fix) (:e 4vec-bitnot) (:e zp) (:e consp) (:e car)
                                        (:e cdr) (:e fnsym-fix) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defund ts-settings-reset-p (env) (equal (svex-eval (ts-row-pre-contact-term "reset_n") env) 0))

(defund ts-settings-canceled-p (env) (or (ts-settings-reset-p env) (ts-settings-clear-p env)))

(defund ts-settings-commit-p (env)
  (and (not (ts-settings-canceled-p env)) (equal (svex-eval (ts-control-phase-form) env) 9)
       (equal (svex-eval (ts-sampler-current-row-form) env) 511)))

(defthmd ts-settings-cancel-matches-reset-or-an-accepted-clear
  (implies (ts-settings-fields-defined-p env)
           (equal (svex-eval (ts-settings-cancel) env) (if (ts-settings-canceled-p env) -1 0)))
  :hints (("Goal" :use ((:instance ts-settings-or-on-booleans
                                   (a (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 0))) (b (ts-settings-clear))))
           :in-theory (union-theories '(ts-settings-cancel ts-settings-canceled-p ts-settings-reset-p
                                        ts-head-clock-eval-constant-test ts-settings-clear-is-the-parser-test
                                        (:e member-equal) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-commit-matches-the-last-uncanceled-crossing
  (implies (ts-settings-fields-defined-p env)
           (equal (svex-eval (ts-settings-commit) env) (if (ts-settings-commit-p env) -1 0)))
  :hints (("Goal" :cases ((ts-settings-canceled-p env))
           :use (ts-settings-cancel-matches-reset-or-an-accepted-clear
                 (:instance ts-settings-not-on-a-boolean (a (ts-settings-cancel)))
                 (:instance ts-settings-logical-and-on-booleans
                                   (forms (list (svex-call 'bitnot (list (ts-settings-cancel)))
                                                (svex-call '=== (list (ts-control-phase-form) 9))
                                                (svex-call '=== (list (ts-sampler-current-row-form) 511))))))
           :in-theory (union-theories '(ts-settings-commit ts-settings-commit-p ts-settings-not-on-a-boolean
                                        ts-settings-cancel-matches-reset-or-an-accepted-clear
                                        ts-head-clock-eval-constant-test ts-settings-all-true-p ts-settings-bools-p
                                        endp car-cons cdr-cons (:e endp) (:e consp) (:e car) (:e cdr)
                                        (:e member-equal) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-typed-inputs-enable-the-comparison
  (implies (ts-settings-fields-defined-p env)
           (equal (svex-eval (ts-settings-defined form) env) (svex-eval form env)))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-fields-defined-p ts-settings-defined
                                        ts-product-clock-defined-operands-select-the-term) (theory 'minimal-theory)))))

(defthmd ts-settings-the-fitted-decoder-implements-the-three-service-tests
  (implies (ts-settings-fields-defined-p env)
           (and (equal (svex-eval (ts-row-pre-contact-term "seed_write") env) (if (ts-settings-accepted-p env) 1 0))
                (equal (svex-eval (ts-control-cancel-form) env) (if (ts-settings-canceled-p env) 1 0))
                (equal (svex-eval (ts-cdf-commit-form) env) (if (ts-settings-commit-p env) 1 0))))
  :hints (("Goal" :use (ts-settings-fitted-acceptance-decoder ts-settings-fitted-cancellation-decoder ts-settings-fitted-commit-decoder)
           :in-theory (union-theories '(ts-settings-typed-inputs-enable-the-comparison ts-settings-expected-control
                                        ts-settings-observed-control ts-settings-authorized-is-the-parser-test
                                        ts-settings-cancel-matches-reset-or-an-accepted-clear
                                        ts-settings-commit-matches-the-last-uncanceled-crossing
                                        ts-rng-width-on-an-integer (:e loghead) (:e natp) (:e equal) (:e integerp))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Check the fitted byte shift and the hold path without constraining the old pending word.

(defun ts-settings-capture-test ()
  (let ((index (ts-settings-port 5 "rx_index")))
    (ts-settings-binary-and
     (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 1))
           (svex-call '=== (list (ts-row-pre-contact-term "rx_valid") 1))
           (svex-call '=== (list (ts-row-pre-contact-term "sending") 0))
           (svex-call '=== (list (ts-settings-port 8 "opcode") 3))
           (svex-call 'bitnot (list (svex-call '=== (list index 0))))
           (svex-call 'bitnot (list (svex-call '=== (list index 1))))
           (svex-call 'bitnot (list (svex-call '=== (list index 2))))
           (svex-call 'bitnot (list (svex-call '=== (list index 19))))))))

(defun ts-settings-next-pending ()
  (s14-public-limit-term 128 (ts-row-fitted-state-form "pending_seed")))

(defun ts-settings-shift-form ()
  (svex-call 'concat (list 120 (svex-call 'partsel (list 8 120 (ts-rng-pending-word)))
                            (ts-settings-port 8 "rx_byte"))))

(defun ts-settings-captured-or-held ()
  (svex-call '?* (list (ts-settings-capture-test) (ts-settings-shift-form) (ts-rng-pending-word))))
(make-event
 (b* ((lhs (ts-settings-defined (ts-settings-next-pending)))
      (rhs (ts-settings-defined (ts-settings-captured-or-held)))
      (diff (s14-public-bit-difference lhs rhs))
      (pf (s14-public-proof-for-difference diff nil)))
   (value `(defthmd ts-settings-physical-pending-word-captures-only-the-decoded-byte
             (equal (svex-eval (ts-settings-defined (ts-settings-next-pending)) env)
                    (svex-eval (ts-settings-defined (ts-settings-captured-or-held)) env))
             :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                              (lhs (ts-settings-defined (ts-settings-next-pending)))
                                              (rhs (ts-settings-defined (ts-settings-captured-or-held)))
                                              (masks nil) (proof ',pf)))
                       :in-theory (union-theories '((:e ts-settings-defined) (:e ts-settings-next-pending)
                                                    (:e ts-settings-captured-or-held) (:e s14-public-bit-difference)
                                                    (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                                                    ts-sampler-no-masks-allow-any-environment (:e integerp))
                                                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))

; Classify settings, reset, CLEAR, sampling commits and ordinary clocks.

(defund ts-settings-decoded-kind (env)
  (cond ((ts-settings-reset-p env) :reset)
        ((ts-settings-clear-p env) :clear)
        ((ts-settings-accepted-p env) :set)
        ((ts-settings-commit-p env) :commit)
        (t :hold)))

(defthmd ts-settings-acceptance-excludes-reset-clear-and-commit
  (implies (ts-settings-accepted-p env)
           (and (not (ts-settings-reset-p env)) (not (ts-settings-clear-p env)) (not (ts-settings-commit-p env))))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-accepted-p ts-settings-clear-p ts-settings-reset-p
                                        ts-settings-commit-p ts-settings-valid-frame-end-p (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-binary-reset-control
  (implies (ts-settings-fields-defined-p env) (bitp (svex-eval (ts-row-pre-contact-term "reset_n") env)))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-fields-defined-p ts-settings-raw-fields
                                        ts-product-clock-defined-operands-p unsigned-byte-p integer-range-p bitp
                                        car-cons cdr-cons endp (:e consp) (:e natp) (:e expt) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

(defthmd ts-settings-known-fields-always-decode-a-supported-generator-action
  (implies (ts-settings-fields-defined-p env)
           (equal (ts-rng-kind env) (ts-settings-decoded-kind env)))
  :hints (("Goal" :use (ts-settings-the-fitted-decoder-implements-the-three-service-tests
                        ts-settings-binary-reset-control ts-settings-acceptance-excludes-reset-clear-and-commit)
           :in-theory (union-theories '(ts-rng-kind ts-rng-branch-pattern ts-rng-gate-fields ts-rng-pattern-matches-p
                                        ts-settings-decoded-kind ts-settings-reset-p ts-settings-canceled-p ts-settings-commit-p
                                        car-cons cdr-cons bitp endp (:e bitp) (:e car) (:e cdr) (:e consp) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defund ts-settings-captures-p (env)
  (let ((index (svex-eval (ts-settings-port 5 "rx_index") env)))
    (and (equal (svex-eval (ts-row-pre-contact-term "reset_n") env) 1)
         (equal (svex-eval (ts-row-pre-contact-term "rx_valid") env) 1)
         (equal (svex-eval (ts-row-pre-contact-term "sending") env) 0)
         (equal (svex-eval (ts-settings-port 8 "opcode") env) 3)
         (not (member-equal index '(0 1 2 19))))))

(defthmd ts-settings-capture-test-decodes-the-seed-byte-slots
  (equal (svex-eval (ts-settings-capture-test) env) (if (ts-settings-captures-p env) -1 0))
  :hints (("Goal"
           :use ((:instance ts-settings-logical-and-on-booleans
                   (forms (list (svex-call '=== (list (ts-row-pre-contact-term "reset_n") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "rx_valid") 1))
                                (svex-call '=== (list (ts-row-pre-contact-term "sending") 0))
                                (svex-call '=== (list (ts-settings-port 8 "opcode") 3))
                                (svex-call 'bitnot (list (svex-call '=== (list (ts-settings-port 5 "rx_index") 0))))
                                (svex-call 'bitnot (list (svex-call '=== (list (ts-settings-port 5 "rx_index") 1))))
                                (svex-call 'bitnot (list (svex-call '=== (list (ts-settings-port 5 "rx_index") 2))))
                                (svex-call 'bitnot (list (svex-call '=== (list (ts-settings-port 5 "rx_index") 19))))))))
           :in-theory (union-theories '(ts-settings-capture-test ts-settings-captures-p ts-settings-bools-p
                                        ts-settings-all-true-p ts-settings-not-on-a-boolean ts-head-clock-eval-constant-test
                                        member-equal car-cons cdr-cons endp (:e member-equal) (:e consp) (:e car)
                                        (:e cdr) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Follow the shifted or held 128-bit data to the next clock.

(defthmd ts-settings-pending-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key "pending_seed") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-settings-pending-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-rng-pending-word)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-settings-next-pending) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-settings-pending-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "pending_seed")))
           :in-theory (union-theories '(ts-rng-pending-word ts-settings-next-pending
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))

                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-settings-shift-byte (pending byte)
  (4vec-concat 120 (4vec-part-select 8 120 pending) byte))

(defthmd ts-settings-partsel-samples-the-pending-word
  (equal (svex-eval (svex-call 'partsel (list 8 120 form)) env) (4vec-part-select 8 120 (svex-eval form env)))
  :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4veclist-fix 4veclist-nth-safe-of-cons ts-row-eval-of-integer
                                        4vec-fix-of-4vec return-type-of-svex-eval.val
                                        car-cons cdr-cons (:e 4vec-fix) (:e zp) (:e consp) (:e fnsym-fix)
                                        (:e integerp) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-settings-shift-form-has-the-exact-byte-and-old-suffix
  (equal (svex-eval (ts-settings-shift-form) env)
         (ts-settings-shift-byte (svex-eval (ts-rng-pending-word) env) (svex-eval (ts-settings-port 8 "rx_byte") env)))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-shift-form ts-settings-shift-byte
                                        ts-settings-partsel-samples-the-pending-word ts-row-eval-constant-width-concat
                                        (:e natp) (:e equal)) (theory 'minimal-theory)))))

(defun ts-settings-pending-after (env pending)
  (if (ts-settings-captures-p env) (ts-settings-shift-byte pending (svex-eval (ts-settings-port 8 "rx_byte") env)) pending))

(defthmd ts-settings-pending-register-follows-the-decoded-byte-on-a-real-edge
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (pending (svex-eval (ts-rng-pending-word) before)))
    (implies (and (bitp rst) (bitp rx) (ts-settings-fields-defined-p before))
             (equal (svex-eval (ts-rng-pending-word) after) (ts-settings-pending-after before pending))))
  :hints (("Goal" :use (ts-settings-pending-observes-the-next-fitted-value
                         (:instance ts-settings-physical-pending-word-captures-only-the-decoded-byte (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-head-clock-eval-boolean-mux (test (ts-settings-capture-test))
                                    (yes (ts-settings-shift-form)) (no (ts-rng-pending-word)) (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-settings-captured-or-held ts-settings-pending-after ts-settings-typed-inputs-enable-the-comparison
                                        ts-settings-capture-test-decodes-the-seed-byte-slots ts-settings-shift-form-has-the-exact-byte-and-old-suffix
                                        (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Model wire order and the fitted byte shift.

(defun ts-settings-wire-bytes (count word)
  (if (zp count) nil
    (cons (loghead 8 word) (ts-settings-wire-bytes (1- count) (logtail 8 word)))))

(defun ts-settings-shift-bytes (bytes pending)
  (if (endp bytes) pending
    (ts-settings-shift-bytes (cdr bytes) (ts-settings-shift-byte pending (car bytes)))))

; Follow known bytes through both components of an arbitrary four-valued word.

(defun ts-settings-lane-shift (lane byte)
  (logapp 120 (loghead 120 (ash lane -8)) byte))

(defthmd ts-settings-shifting-a-known-byte-updates-both-four-valued-lanes
  (implies (integerp byte)
           (equal (ts-settings-shift-byte pending byte)
                  (4vec (ts-settings-lane-shift (4vec->upper pending) byte)
                        (ts-settings-lane-shift (4vec->lower pending) byte))))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-shift-byte ts-settings-lane-shift
                                        4vec-concat 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                        4vec->upper-of-4vec 4vec->lower-of-4vec 4vec->upper 4vec->lower
                                        2vec 2vec-p 2vec->val 4vec-p ifix acl2::lifix (:e acl2::lifix) (:e 2vec-p) (:e 2vec->val)
                                        (:e <) (:e unary--) (:e integerp) (:e equal)
                                        (:type-prescription ash) (:type-prescription logapp) (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-settings-lane-fold (bytes lane)
  (if (endp bytes) lane
    (ts-settings-lane-fold (cdr bytes) (ts-settings-lane-shift lane (car bytes)))))

(defthmd ts-settings-shift-produces-a-vector
  (4vec-p (ts-settings-shift-byte pending byte))
  :hints (("Goal" :in-theory (enable ts-settings-shift-byte 4vec-p-of-4vec-concat))))

(defthmd ts-settings-known-byte-advances-both-lanes
  (implies (integerp byte)
           (and (equal (4vec->upper (ts-settings-shift-byte pending byte))
                       (ts-settings-lane-shift (4vec->upper pending) byte))
                (equal (4vec->lower (ts-settings-shift-byte pending byte))
                       (ts-settings-lane-shift (4vec->lower pending) byte))))
  :hints (("Goal" :use ts-settings-shifting-a-known-byte-updates-both-four-valued-lanes
           :in-theory (union-theories '(4vec->upper-of-4vec 4vec->lower-of-4vec ts-settings-lane-shift ifix
                                        (:type-prescription logapp)) (theory 'minimal-theory)))))

(defthmd ts-settings-known-bytes-advance-the-two-lanes-independently
  (implies (and (4vec-p pending) (integer-listp bytes))
           (equal (ts-settings-shift-bytes bytes pending)
                  (4vec (ts-settings-lane-fold bytes (4vec->upper pending))
                        (ts-settings-lane-fold bytes (4vec->lower pending)))))
  :hints (("Goal" :induct (ts-settings-shift-bytes bytes pending)
           :expand ((ts-settings-shift-bytes bytes pending) (:free (lane) (ts-settings-lane-fold bytes lane)))
           :in-theory (union-theories '((:induction ts-settings-shift-bytes) ts-settings-known-byte-advances-both-lanes
                                        ts-settings-shift-produces-a-vector 4vec-of-fields 4vec-fix-of-4vec
                                        integer-listp endp car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/1" :use ((:instance 4vec-fix-is-4vec-of-fields (x pending)))
           :in-theory (union-theories '(4vec-fix-of-4vec endp) (theory 'minimal-theory)))))

(fgl::def-fgl-thm ts-settings-sixteen-bytes-overwrite-one-lane
  (implies (and (unsigned-byte-p 128 word) (unsigned-byte-p 128 lane))
           (equal (ts-settings-lane-fold (ts-settings-wire-bytes 16 word) lane) word))
  :rule-classes nil :hints (("Goal" :in-theory (enable ts-settings-wire-bytes ts-settings-lane-fold ts-settings-lane-shift))))

; Both components of the pending register are 128 bits wide.

(defthmd ts-settings-pending-bits-are-width-limited
  (let ((pending (svex-eval (ts-rng-pending-word) env)))
    (and (unsigned-byte-p 128 (4vec->upper pending)) (unsigned-byte-p 128 (4vec->lower pending))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-rng-pending-word s14-public-limit-term ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer 4vec-concat 4vec->upper-of-4vec 4vec->lower-of-4vec
                                        4vec-of-fields 4vec-fix-of-4vec return-type-of-svex-eval.val
                                        2vec-p 2vec->val bitops::logapp-of-j-0 bitops::unsigned-byte-p-of-loghead
                                        ifix (:type-prescription acl2::loghead-type)
                                         (:e 4vec->lower) (:e 4vec->upper) (:e ifix)
                                        (:e acl2::lifix) (:e 2vec-p) (:e 2vec->val) (:e nfix) (:e natp) (:e <) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not-induct t)))

; Extract actions and captured bytes from the finite physical pin history.

(defun ts-settings-pin-step (env)
  (list (ts-settings-decoded-kind env)
        (if (ts-settings-captures-p env) (svex-eval (ts-settings-port 8 "rx_byte") env) nil)))

(defun ts-settings-decoded-steps (pins prior)
  (if (endp pins) nil
    (cons (ts-settings-pin-step (ts-row-edge-env (caar pins) (cadar pins) prior))
          (ts-settings-decoded-steps (cdr pins) (ts-row-state-after prior (car pins))))))

(defun ts-settings-typed-pins-p (pins prior)
  (if (endp pins) t
    (and (bitp (caar pins)) (bitp (cadar pins))
         (ts-settings-fields-defined-p (ts-row-edge-env (caar pins) (cadar pins) prior))
         (ts-settings-typed-pins-p (cdr pins) (ts-row-state-after prior (car pins))))))

(defun ts-settings-next-payload (step pending)
  (if (integerp (cadr step)) (ts-settings-shift-byte pending (cadr step)) pending))

(defun ts-settings-action (step pending)
  (if (eq (car step) :set) (list :set pending) (list (car step))))

(defun ts-settings-actions (steps pending)
  (if (endp steps) nil
    (cons (ts-settings-action (car steps) pending)
          (ts-settings-actions (cdr steps) (ts-settings-next-payload (car steps) pending)))))

(defun ts-settings-captured-bytes (steps)
  (if (endp steps) nil
    (let ((rest (ts-settings-captured-bytes (cdr steps))) (byte (cadar steps)))
      (if (integerp byte) (cons byte rest) rest))))

(defthmd ts-settings-rx-byte-has-eight-bits
  (implies (ts-settings-fields-defined-p env) (unsigned-byte-p 8 (svex-eval (ts-settings-port 8 "rx_byte") env)))
  :hints (("Goal" :in-theory (union-theories '(ts-settings-fields-defined-p ts-settings-raw-fields
                                        ts-product-clock-defined-operands-p car-cons cdr-cons endp (:e consp)
                                        (:e natp) (:e equal)) (theory 'minimal-theory)))))

(defthmd ts-settings-packet-tests-supply-the-action-and-next-payload
  (let ((step (ts-settings-pin-step env)))
    (implies (and (ts-settings-fields-defined-p env) (equal pending (svex-eval (ts-rng-pending-word) env)))
             (and (equal (ts-rng-observed-action env) (ts-settings-action step pending))
                  (equal (ts-settings-pending-after env pending) (ts-settings-next-payload step pending)))))
  :hints (("Goal" :use (ts-settings-known-fields-always-decode-a-supported-generator-action ts-settings-rx-byte-has-eight-bits)
           :in-theory (union-theories '(ts-rng-observed-action ts-settings-pin-step ts-settings-action
                                        ts-settings-pending-after ts-settings-next-payload unsigned-byte-p integer-range-p
                                        car-cons cdr-cons (:e integerp) (:e expt) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-settings-pins-induction (pins prior pending)
  (if (endp pins) (list prior pending)
    (let ((step (ts-settings-pin-step (ts-row-edge-env (caar pins) (cadar pins) prior))))
      (ts-settings-pins-induction (cdr pins) (ts-row-state-after prior (car pins)) (ts-settings-next-payload step pending)))))

(defthmd ts-settings-one-frame-edge-supplies-the-next-pending-value
  (let* ((before (ts-row-edge-env (caar pins) (cadar pins) prior))
         (step (ts-settings-pin-step before))
         (after (ts-rng-first-env (cdr pins) (ts-row-state-after prior (car pins)) next-rst next-rx)))
    (implies (and (consp pins) (ts-settings-typed-pins-p pins prior)
                  (equal (svex-eval (ts-rng-pending-word) before) pending))
             (and (equal (ts-rng-observed-action before) (ts-settings-action step pending))
                  (equal (svex-eval (ts-rng-pending-word) after) (ts-settings-next-payload step pending)))))
  :hints (("Goal" :cases ((consp (cdr pins)))
           :use ((:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (car pins)))
                 (:instance ts-settings-packet-tests-supply-the-action-and-next-payload (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
                 (:instance ts-settings-pending-register-follows-the-decoded-byte-on-a-real-edge (rst (caar pins)) (rx (cadar pins)))
                 (:instance ts-settings-pending-register-follows-the-decoded-byte-on-a-real-edge (rst (caar pins)) (rx (cadar pins))
                            (next-rst (caadr pins)) (next-rx (cadadr pins))))
           :expand ((ts-settings-typed-pins-p pins prior))
           :in-theory (union-theories '(ts-rng-first-env endp) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-packet-history-determines-every-seed-action-and-payload
  (let ((first (ts-rng-first-env pins prior next-rst next-rx))
        (end (ts-row-edge-env next-rst next-rx (ts-row-replay pins prior)))
        (steps (ts-settings-decoded-steps pins prior)))
    (implies (and (ts-settings-typed-pins-p pins prior) (equal (svex-eval (ts-rng-pending-word) first) pending))
             (and (equal (ts-rng-pin-actions pins prior) (ts-settings-actions steps pending))
                  (equal (svex-eval (ts-rng-pending-word) end)
                         (ts-settings-shift-bytes (ts-settings-captured-bytes steps) pending)))))
  :hints (("Goal" :induct (ts-settings-pins-induction pins prior pending)
           :in-theory (union-theories '((:induction ts-settings-pins-induction) endp) (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ts-settings-one-frame-edge-supplies-the-next-pending-value
           :expand ((ts-settings-typed-pins-p pins prior) (ts-row-replay pins prior) (ts-rng-pin-actions pins prior)
                    (ts-settings-decoded-steps pins prior) (:free (a d) (ts-settings-actions (cons a d) pending))
                    (:free (a d) (ts-settings-captured-bytes (cons a d)))
                    (:free (a d) (ts-settings-shift-bytes (cons a d) pending)))
           :in-theory (union-theories '(ts-rng-first-env ts-settings-next-payload endp (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-row-replay pins prior) (ts-rng-pin-actions pins prior) (ts-settings-decoded-steps pins prior))
           :in-theory (union-theories '(ts-rng-first-env ts-settings-actions ts-settings-captured-bytes ts-settings-shift-bytes
                                        endp (:e endp)) (theory 'minimal-theory)))))

; A complete SETTINGS frame replaces all of the prior bits and loads both generator pairs.

(defthmd ts-settings-wire-encoding-contains-integer-bytes
  (integer-listp (ts-settings-wire-bytes n word))
  :hints (("Goal" :induct (ts-settings-wire-bytes n word)
           :in-theory (union-theories '(ts-settings-wire-bytes integer-listp car-cons cdr-cons
                                        (:type-prescription acl2::loghead-type) (:e integer-listp) (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd ts-settings-word-assembled-from-sixteen-bytes-has-no-prior-state-bits
  (let ((pending (svex-eval (ts-rng-pending-word) env)))
    (implies (unsigned-byte-p 128 word)
             (equal (ts-settings-shift-bytes (ts-settings-wire-bytes 16 word) pending) word)))
  :hints (("Goal" :use (ts-settings-pending-bits-are-width-limited
                        (:instance ts-settings-known-bytes-advance-the-two-lanes-independently
                                   (bytes (ts-settings-wire-bytes 16 word)) (pending (svex-eval (ts-rng-pending-word) env)))
                        (:instance ts-settings-sixteen-bytes-overwrite-one-lane (lane (4vec->upper (svex-eval (ts-rng-pending-word) env))))
                        (:instance ts-settings-sixteen-bytes-overwrite-one-lane (lane (4vec->lower (svex-eval (ts-rng-pending-word) env)))))
           :in-theory (union-theories '(ts-settings-wire-encoding-contains-integer-bytes return-type-of-svex-eval.val
                                        4vec unsigned-byte-p integer-range-p ifix acl2::lifix (:e expt) (:e integerp) (:e equal))
                                      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-settings-a-complete-fitted-settings-frame-loads-the-transmitted-seed
  (let* ((end (ts-row-edge-env rst rx (ts-row-replay pins prior)))
         (steps (ts-settings-decoded-steps pins prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after (ts-row-replay pins prior) (list rst rx)))))
    (implies (and (unsigned-byte-p 128 word) (ts-settings-typed-pins-p pins prior)
                  (equal (ts-settings-captured-bytes steps) (ts-settings-wire-bytes 16 word))
                  (bitp rst) (bitp rx) (ts-settings-fields-defined-p end) (ts-settings-accepted-p end))
             (and (equal (ts-rng-observed-action end) (list :set word))
                  (equal (ts-rng-configured-words after) (acl2::ts-initial word))
                  (equal (ts-rng-current-words after) (acl2::ts-initial word)))))
  :hints (("Goal" :use ((:instance ts-settings-packet-history-determines-every-seed-action-and-payload
                                   (next-rst rst) (next-rx rx)
                                   (pending (svex-eval (ts-rng-pending-word) (ts-rng-first-env pins prior rst rx))))
                        (:instance ts-settings-word-assembled-from-sixteen-bytes-has-no-prior-state-bits
                                   (env (ts-rng-first-env pins prior rst rx)))
                        (:instance ts-settings-known-fields-always-decode-a-supported-generator-action
                                   (env (ts-row-edge-env rst rx (ts-row-replay pins prior))))
                        (:instance ts-settings-acceptance-excludes-reset-clear-and-commit
                                   (env (ts-row-edge-env rst rx (ts-row-replay pins prior))))
                        (:instance ts-rng-set-edge-computes-both-pairs (env (ts-row-edge-env rst rx (ts-row-replay pins prior))))
                        (:instance ts-rng-post-clock-words-are-the-four-physical-next-values (prior (ts-row-replay pins prior))))
           :in-theory (union-theories '(ts-rng-observed-action ts-rng-kind ts-settings-decoded-kind
                                        ts-rng-configuration-after ts-rng-generator-after car-cons cdr-cons
                                        (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
