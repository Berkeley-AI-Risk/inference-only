(in-package "SV")
(include-book "fitted-cdf-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The fitted selected register is shared with the service output port.

(defun ts-cdf-result-word () (s14-public-limit-term 9 (svex-var (s14-public-register-key "selected"))))
(defun ts-cdf-next-result-word () (s14-public-limit-term 9 (ts-row-fitted-state-form "selected")))
(defun ts-cdf-final-product-result () (ts-product-clock-guard-at-final-index (ts-cdf-next-result-word)))
(ts-control-check 7 t (ts-cdf-final-product-result) 0 ts-cdf-final-product-clears-result)

; Check the fitted prefix and choice muxes.

(defun ts-cdf-next-prefix-reference ()
  (s14-public-limit-term 40 (svex-call '+ (list (ts-product-clock-selection-prefix)
                                               (ts-score-path-read-word-form)))))

(defun ts-cdf-choice-reference ()
  (let ((before (svex-call '< (list (ts-product-clock-target-word) (ts-product-clock-selection-prefix))))
        (inside (svex-call '< (list (ts-product-clock-target-word) (ts-cdf-next-prefix-reference)))))
    (svex-call '?* (list before (ts-cdf-result-word)
                         (svex-call '?* (list inside (ts-sampler-current-row-form) (ts-cdf-result-word)))))))

(defun ts-cdf-choice-fields ()
  (list (ts-product-clock-selection-prefix) (ts-score-path-read-word-form) (ts-product-clock-target-word)
        (ts-sampler-current-row-form) (ts-cdf-result-word)))

(defun ts-cdf-data-guarded (form)
  (ts-product-clock-guarded '(40 40 40 9 9) (ts-cdf-choice-fields) form))

(defun ts-cdf-guarded-next-prefix () (ts-cdf-data-guarded (ts-product-clock-next-selection-prefix)))
(defun ts-cdf-guarded-ref-prefix () (ts-cdf-data-guarded (ts-cdf-next-prefix-reference)))
(defun ts-cdf-guarded-next-choice () (ts-cdf-data-guarded (ts-cdf-next-result-word)))
(defun ts-cdf-guarded-ref-choice () (ts-cdf-data-guarded (ts-cdf-choice-reference)))

(ts-control-check 8 t (ts-cdf-next-result-word) (ts-cdf-result-word) ts-cdf-read-keeps-choice)
(ts-control-check 8 t (ts-product-clock-next-selection-prefix) (ts-product-clock-selection-prefix)
                  ts-cdf-read-keeps-prefix)
(ts-control-check 9 t (ts-cdf-guarded-next-prefix) (ts-cdf-guarded-ref-prefix)
                  ts-cdf-cross-adds-the-physical-read-word)
(ts-control-check 9 t (ts-cdf-guarded-next-choice) (ts-cdf-guarded-ref-choice)
                  ts-cdf-cross-selects-the-interval-that-contains-the-target)

; Follow the commit and data pins to the tape write.

(defun ts-cdf-commit-form () (ts-row-pre-contact-term "commit"))

(defun ts-cdf-last-row-bit ()
  (s14-public-limit-term 1 (svex-call '=== (list (ts-sampler-current-row-form) 511))))

(defun ts-cdf-guarded-commit () (ts-mass-scan-when-row-defined (ts-cdf-commit-form)))
(defun ts-cdf-guarded-last-row () (ts-mass-scan-when-row-defined (ts-cdf-last-row-bit)))
(ts-control-check 8 t (ts-cdf-commit-form) 0 ts-cdf-read-does-not-commit)
(ts-control-check 9 t (ts-cdf-guarded-commit) (ts-cdf-guarded-last-row) ts-cdf-commit-is-the-last-cross)

(defun ts-cdf-tape-payload-bits (count i)
  (if (zp count) nil
    (cons (ts-row-pre-contact-term (concatenate 'string "tape_write_data[" (str::natstr i) "]"))
          (ts-cdf-tape-payload-bits (1- count) (1+ i)))))

(defun ts-cdf-tape-payload () (ts-row-pack-bits (ts-cdf-tape-payload-bits 9 0)))

(defun ts-cdf-at-commit (form)
  (svex-call '?* (list (svex-call '=== (list (ts-cdf-commit-form) 1)) form 0)))

(defun ts-cdf-commit-payload () (ts-cdf-at-commit (ts-cdf-data-guarded (ts-cdf-tape-payload))))
(defun ts-cdf-commit-choice () (ts-cdf-at-commit (ts-cdf-guarded-ref-choice)))
(defun ts-cdf-commit-write-enable () (ts-cdf-at-commit (ts-row-pre-contact-term "tape_write")))

(ts-control-check 9 t (ts-cdf-commit-payload) (ts-cdf-commit-choice) ts-cdf-commit-drives-the-choice-on-the-tape)
(ts-control-check 9 t (ts-cdf-commit-write-enable) (ts-cdf-at-commit 1) ts-cdf-commit-enables-the-tape-write)

; Interpret the fitted register updates as a numerical interval test.

(defthmd ts-cdf-choice-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key "selected") (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                               (:e svex-env-boundp) (:e car) (:e cdr))
                                             (theory 'minimal-theory)))))

(defthmd ts-cdf-choice-observes-the-next-fitted-value
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-cdf-result-word)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-cdf-next-result-word) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-cdf-choice-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name "selected")))
           :in-theory (union-theories '(ts-cdf-result-word ts-cdf-next-result-word
                                        s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append ts-row-state-after (:e s14-public-register-key)
                                        mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-prefix-addition-is-the-numerical-sum
  (let ((total (svex-eval (ts-product-clock-selection-prefix) env))
        (mass (svex-eval (ts-score-path-read-word-form) env)))
    (implies (and (integerp total) (integerp mass))
             (equal (svex-eval (ts-cdf-next-prefix-reference) env)
                    (loghead 40 (+ total mass)))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-fitted-binary-addition-on-known-operands
                            (a (ts-product-clock-selection-prefix)) (b (ts-score-path-read-word-form)))
                 (:instance ts-row-eval-constant-width-concat (width 40)
                            (low (svex-call '+ (list (ts-product-clock-selection-prefix) (ts-score-path-read-word-form))))
                            (high 0)))
           :in-theory (union-theories '(ts-cdf-next-prefix-reference s14-public-limit-term
                                        ts-row-eval-of-integer
                                        (:e natp) (:e integerp) (:e equal)
                                        2vec-p 2vec->val 2vec 4vec-concat 4vec-p 4vec->upper 4vec->lower 4vec
                                        ifix acl2::lifix bitops::logapp-of-j-0 (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-known-comparison
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call '< (list a b)) env)
                  (if (< (svex-eval a env) (svex-eval b env)) -1 0)))
  :hints (("Goal"
           :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4vec-< bool->vec 4vec-p-when-integerp 2vec-p 2vec->val 2vec 4vec ifix acl2::lifix
                                        4vec->upper 4vec->lower
                                        4veclist-fix 4veclist-nth-safe-of-cons 4vec-fix
                                        car-cons cdr-cons (:e consp) (:e fnsym-fix) (:e zp)
                                        (:e binary-+) (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-defined-fields-select-the-expression
  (implies (ts-product-clock-defined-operands-p '(40 40 40 9 9) (ts-cdf-choice-fields) env)
           (equal (svex-eval (ts-cdf-data-guarded form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-product-clock-defined-operands-select-the-term
                                   (sizes '(40 40 40 9 9)) (forms (ts-cdf-choice-fields)) (body form)))
           :in-theory (union-theories '(ts-cdf-data-guarded) (theory 'minimal-theory)))))

(defthmd ts-cdf-numerical-crossing-chooses-the-current-or-previous-row
  (let ((prefix (svex-eval (ts-product-clock-selection-prefix) env))
        (mass (svex-eval (ts-score-path-read-word-form) env))
        (target (svex-eval (ts-product-clock-target-word) env))
        (row (svex-eval (ts-sampler-current-row-form) env))
        (old (svex-eval (ts-cdf-result-word) env)))
    (implies (and (integerp prefix) (integerp mass) (integerp target))
             (equal (svex-eval (ts-cdf-choice-reference) env)
                    (if (and (<= prefix target) (< target (loghead 40 (+ prefix mass)))) row old))))
  :hints (("Goal"
           :cases ((< (svex-eval (ts-product-clock-target-word) env)
                      (svex-eval (ts-product-clock-selection-prefix) env))
                   (< (svex-eval (ts-product-clock-target-word) env)
                      (loghead 40 (+ (svex-eval (ts-product-clock-selection-prefix) env)
                                     (svex-eval (ts-score-path-read-word-form) env)))))
           :in-theory (union-theories '(ts-cdf-choice-reference ts-cdf-known-comparison
                         ts-head-clock-eval-boolean-mux ts-cdf-prefix-addition-is-the-numerical-sum
                         (:type-prescription acl2::loghead-type) (:e integerp) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-live-cross-updates-the-prefix-and-selected-registers
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (prefix (svex-eval (ts-product-clock-selection-prefix) before))
         (mass (svex-eval (ts-score-path-read-word-form) before))
         (target (svex-eval (ts-product-clock-target-word) before))
         (row (svex-eval (ts-sampler-current-row-form) before))
         (old (svex-eval (ts-cdf-result-word) before)))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 9 t before)
                  (unsigned-byte-p 40 prefix) (unsigned-byte-p 40 mass) (unsigned-byte-p 40 target)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 old)
                  (unsigned-byte-p 40 (+ prefix mass)))
             (and (equal (svex-eval (ts-product-clock-selection-prefix) after) (+ prefix mass))
                  (equal (svex-eval (ts-cdf-result-word) after)
                         (if (acl2::ts-cdf-cross-p prefix mass target) row old)))))
  :hints (("Goal" :use (ts-cdf-choice-observes-the-next-fitted-value
                         ts-product-clock-selection-prefix-observes-the-next-fitted-value
                         (:instance ts-cdf-cross-adds-the-physical-read-word (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-cdf-cross-selects-the-interval-that-contains-the-target (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-cdf-guarded-next-prefix ts-cdf-guarded-ref-prefix
                                        ts-cdf-guarded-next-choice ts-cdf-guarded-ref-choice
                                        ts-cdf-defined-fields-select-the-expression ts-cdf-choice-fields
                                        ts-product-clock-defined-operands-p
                                        ts-cdf-numerical-crossing-chooses-the-current-or-previous-row
                                        ts-cdf-prefix-addition-is-the-numerical-sum acl2::loghead-identity
                                        acl2::ts-cdf-cross-p unsigned-byte-p integer-range-p
                                        nfix ifix natp endp car-cons cdr-cons (:e expt)
                                        (:e consp) (:e integerp) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the commit clock and the token actually written on that edge.

(defthmd ts-cdf-product-initializes-the-retained-choice
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 7 t before)
                  (equal (svex-eval (ts-product-clock-index-word) before) 63))
             (equal (svex-eval (ts-cdf-result-word) after) 0)))
  :hints (("Goal" :use (ts-cdf-choice-observes-the-next-fitted-value
                         (:instance ts-cdf-final-product-clears-result (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-product-clock-final-index-selects-the-term
                                    (env (ts-row-edge-env rst rx prior)) (form (ts-cdf-next-result-word))))
           :in-theory (union-theories '(ts-cdf-final-product-result ts-row-eval-of-integer
                                        (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-live-read-retains-the-prefix-and-choice
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 8 t before))
             (and (equal (svex-eval (ts-product-clock-selection-prefix) after)
                         (svex-eval (ts-product-clock-selection-prefix) before))
                  (equal (svex-eval (ts-cdf-result-word) after) (svex-eval (ts-cdf-result-word) before)))))
  :hints (("Goal" :use (ts-cdf-choice-observes-the-next-fitted-value
                        ts-product-clock-selection-prefix-observes-the-next-fitted-value
                        (:instance ts-cdf-read-keeps-choice (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-cdf-read-keeps-prefix (env (ts-row-edge-env rst rx prior))))
           :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-commit-is-one-exactly-on-row-511
  (let ((row (svex-eval (ts-sampler-current-row-form) env)))
    (implies (and (unsigned-byte-p 9 row) (ts-control-live-phase-p 9 t env))
             (equal (svex-eval (ts-cdf-commit-form) env) (if (equal row 511) 1 0))))
  :hints (("Goal"
           :use (ts-cdf-commit-is-the-last-cross
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-cdf-commit-form)))
                 (:instance ts-mass-scan-row-defined-selects-the-term (form (ts-cdf-last-row-bit)))
                 (:instance ts-head-clock-eval-constant-test (form (ts-sampler-current-row-form)) (n 511))
                 (:instance ts-row-eval-constant-width-concat (width 1)
                            (low (svex-call '=== (list (ts-sampler-current-row-form) 511))) (high 0)))
           :cases ((equal (svex-eval (ts-sampler-current-row-form) env) 511))
           :in-theory (union-theories '(ts-cdf-guarded-commit ts-cdf-guarded-last-row ts-cdf-last-row-bit
                                        s14-public-limit-term ts-row-eval-of-integer
                                        (:e 4vec-concat) (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-commit-guard-selects-its-expression
  (implies (equal (svex-eval (ts-cdf-commit-form) env) 1)
           (equal (svex-eval (ts-cdf-at-commit form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-head-clock-eval-constant-test (form (ts-cdf-commit-form)) (n 1))
                         (:instance ts-sampler-svex-true-guard-selects-the-expression
                                    (guard (svex-call '=== (list (ts-cdf-commit-form) 1)))))
           :in-theory (union-theories '(ts-cdf-at-commit (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-cdf-final-cross-writes-the-numerically-selected-token
  (let ((prefix (svex-eval (ts-product-clock-selection-prefix) env))
        (mass (svex-eval (ts-score-path-read-word-form) env))
        (target (svex-eval (ts-product-clock-target-word) env))
        (old (svex-eval (ts-cdf-result-word) env)))
    (implies (and (ts-control-live-phase-p 9 t env)
                  (equal (svex-eval (ts-sampler-current-row-form) env) 511)
                  (unsigned-byte-p 9 old) (unsigned-byte-p 40 prefix) (unsigned-byte-p 40 mass)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 40 (+ prefix mass)))
             (and (equal (svex-eval (ts-cdf-commit-form) env) 1)
                  (equal (svex-eval (ts-row-pre-contact-term "tape_write") env) 1)
                  (equal (svex-eval (ts-cdf-tape-payload) env)
                         (if (acl2::ts-cdf-cross-p prefix mass target) 511 old)))))
  :hints (("Goal" :use (ts-cdf-commit-is-one-exactly-on-row-511 ts-cdf-commit-enables-the-tape-write
                         ts-cdf-commit-drives-the-choice-on-the-tape)
           :in-theory (union-theories '(ts-cdf-commit-guard-selects-its-expression
                          ts-cdf-commit-write-enable ts-cdf-commit-payload ts-cdf-commit-choice ts-cdf-guarded-ref-choice
                          ts-cdf-defined-fields-select-the-expression ts-cdf-choice-fields
                          ts-product-clock-defined-operands-p ts-cdf-numerical-crossing-chooses-the-current-or-previous-row
                          acl2::loghead-identity acl2::ts-cdf-cross-p nfix ifix natp
                          unsigned-byte-p integer-range-p ts-row-eval-of-integer endp car-cons cdr-cons
                          (:e <) (:e expt) (:e consp) (:e integerp) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
