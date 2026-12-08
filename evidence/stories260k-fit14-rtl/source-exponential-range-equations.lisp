(in-package "SV")

(include-book "source-exponential-transactions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; The range flag is sticky. The extracted clock equation gives reset and
; CLEAR priority and identifies two ways to set the flag: an enabled
; out-of-range index and a valid prior response with an invalid ROM word.

(defund s260-exp-prior-rom-word-expression ()
  '(? (concat 1 "endpoint_select_q" 0) "endpoint_value" "low_data_q"))
(defund s260-exp-prior-invalid-encoding-expression ()
  (b* ((old (s260-exp-prior-rom-word-expression)))
    `(bitor (bitor (rsh 31 ,old) (== (concat 32 ,old 0) 0))
            (< 1073741824 (concat 32 ,old 0)))))
(defund s260-exp-current-bad-index-expression ()
  '(< 4096 (concat 13 "index_i" 0)))
(defund s260-exp-range-flag-expression ()
  '(concat 1
     (?* (bitor (concat 1 (bitnot (? (bitsel 0 "rst_n") "rst_n" "rst_n")) 0)
                (concat 1 "clear_i" 0))
         0
         (?* (bitor (bitand (concat 1 "request_valid_i" 0) "bad-request-index")
                    (bitand (concat 1 "response_valid_q" 0) "invalid-old-encoding"))
             1 "range_fault_o"))
     0))

(defund s260-exp-range-condition-bindings ()
  (list (cons "bad-request-index" (s260-exp-current-bad-index-expression))
        (cons "invalid-old-encoding" (s260-exp-prior-invalid-encoding-expression))))

(defthmd s260-the-extracted-exponential-range-expression-uses-the-two-error-conditions
  (equal (nth 5 (s260-exp-edge-forms))
         (svex-compose (s260-exp-range-flag-expression) (s260-exp-range-condition-bindings)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-exp-edge-forms)
                                                (:e s260-exp-range-flag-expression)
                                                (:e s260-exp-range-condition-bindings)
                                                (:e svex-compose) (:e nth) (:e equal))
                                              (theory 'minimal-theory)))))

(defund s260-exp-safe-range-row (req valid)
  (append '(("rst_n" . 1) ("clear_i" . 0) ("range_fault_o" . 0))
          (list (cons "request_valid_i" req) (cons "response_valid_q" valid))
          (if (equal req 1) '(("bad-request-index" . 0)) nil)
          (if (equal valid 1) '(("invalid-old-encoding" . 0)) nil)))

(defthmd s260-exponential-safe-range-rows-set-zero
  (and (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) '(("rst_n" . 0))) '(0))
       (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) '(("clear_i" . 1))) '(0))
       (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) (s260-exp-safe-range-row 0 0)) '(0))
       (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) (s260-exp-safe-range-row 0 1)) '(0))
       (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) (s260-exp-safe-range-row 1 0)) '(0))
       (equal (s260-specialize-expressions (list (s260-exp-range-flag-expression)) (s260-exp-safe-range-row 1 1)) '(0)))
  :hints (("Goal" :in-theory (union-theories
                  '((:e s260-specialize-expressions) (:e s260-exp-range-flag-expression) (:e s260-exp-safe-range-row)
                    (:e equal) (:e cons))
                  (theory 'minimal-theory)))))

(defthmd s260-zero-exponential-expression-denotes-zero
  (equal (svex-eval 0 env) 0)
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val))))

(defthmd s260-exponential-safe-range-row-denotes-zero
  (implies (and (bitp req) (bitp valid)
                (or (s260-binding-agrees-p '(("rst_n" . 0)) env)
                    (s260-binding-agrees-p '(("clear_i" . 1)) env)
                    (s260-binding-agrees-p (s260-exp-safe-range-row req valid) env)))
           (equal (svex-eval (s260-exp-range-flag-expression) env) 0))
  :hints (("Goal" :cases ((equal req 0) (equal valid 0))
           :use (s260-exponential-safe-range-rows-set-zero
                 (:instance s260-specialized-expressions-denote
                   (xs (list (s260-exp-range-flag-expression))) (bindings '(("rst_n" . 0))))
                 (:instance s260-specialized-expressions-denote
                   (xs (list (s260-exp-range-flag-expression))) (bindings '(("clear_i" . 1))))
                 (:instance s260-specialized-expressions-denote
                   (xs (list (s260-exp-range-flag-expression))) (bindings (s260-exp-safe-range-row req valid))))
           :in-theory (union-theories '(svexlist-eval s260-zero-exponential-expression-denotes-zero bitp (:e bitp) (:e consp) (:e equal)
                                       (:e s260-exp-safe-range-row) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defund s260-exp-range-expression-env (env)
  (append (svex-alist-eval (s260-exp-range-condition-bindings) env) env))

(defthmd s260-exp-range-eval-uses-both-old-error-predicates
  (equal (svex-eval (nth 5 (s260-exp-edge-forms)) env)
         (svex-eval (s260-exp-range-flag-expression) (s260-exp-range-expression-env env)))
  :hints (("Goal" :use (s260-the-extracted-exponential-range-expression-uses-the-two-error-conditions)
           :in-theory (union-theories '(s260-exp-range-expression-env svex-eval-of-svex-compose)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-range-env-shares-control-and-exposes-both-error-conditions
  (let ((combined (s260-exp-range-expression-env env)))
    (and (equal (svex-env-lookup "rst_n" combined) (svex-env-lookup "rst_n" env))
         (equal (svex-env-lookup "clear_i" combined) (svex-env-lookup "clear_i" env))
         (equal (svex-env-lookup "request_valid_i" combined) (svex-env-lookup "request_valid_i" env))
         (equal (svex-env-lookup "response_valid_q" combined) (svex-env-lookup "response_valid_q" env))
         (equal (svex-env-lookup "range_fault_o" combined) (svex-env-lookup "range_fault_o" env))
         (equal (svex-env-lookup "bad-request-index" combined)
                (svex-eval (s260-exp-current-bad-index-expression) env))
         (equal (svex-env-lookup "invalid-old-encoding" combined)
                (svex-eval (s260-exp-prior-invalid-encoding-expression) env))))
  :hints (("Goal" :in-theory (e/d (s260-exp-range-expression-env s260-exp-range-condition-bindings
                                   svex-env-lookup svex-alist-eval)
                                  (svex-eval s260-exp-prior-invalid-encoding-expression
                                   s260-exp-current-bad-index-expression)))))

(defthmd s260-exp-enabling-a-legal-index-does-not-raise-the-index-error
  (let ((idx (svex-env-lookup "index_i" env)))
    (implies (and (natp idx) (<= idx 4096))
             (equal (svex-eval (s260-exp-current-bad-index-expression) env) 0)))
  :hints (("Goal" :in-theory (e/d (s260-exp-current-bad-index-expression svex-eval svexlist-eval svex-apply
                                   svex-kind svex-var->name 4vec-< 4vec-concat
                                   4vec 4vec-fix 2vec-p 2vec->val 2vec 4vec->upper 4vec->lower)
                                  (svex-env-lookup))
           :do-not-induct t)))

(defund s260-exp-observed-state-names ()
  '("response_valid_q" "response_index_fault_q" "endpoint_select_q" "endpoint_value" "low_data_q"))

(defund s260-exp-observed-status-expressions ()
  (list '(concat 1 "response_valid_q" 0)
        `(bitand (concat 1 "response_valid_q" 0)
                 (bitor (concat 1 "response_index_fault_q" 0)
                        (concat 1 ,(s260-exp-prior-invalid-encoding-expression) 0)))))

(defthmd s260-exp-valid-and-fault-share-the-raw-response-registers
  (s260-projected-circuit-okp
     (s260-exp-paths '("response_valid_o" "response_fault_o"))
     (s260-exp-paths (s260-exp-observed-state-names))
     (s260-exp-observed-state-names) (s260-exp-observed-status-expressions)
     (s260-rom-probe-table) nil)
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp)
                                                (:e s260-exp-paths) (:e s260-rom-probe-table)
                                                (:e s260-exp-observed-state-names)
                                                (:e s260-exp-observed-status-expressions))
                                              (theory 'minimal-theory)))))

(defthmd s260-exp-observed-low-status-denotes-its-registers
  (let ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (equal (s260-port-values (s260-exp-paths '("response_valid_o" "response_fault_o")) pre)
           (svexlist-eval
             (s260-exp-observed-status-expressions)
             (pairlis$ (s260-exp-observed-state-names)
               (s260-rom-values (s260-exp-paths (s260-exp-observed-state-names)) pre fixed)))))
  :hints (("Goal" :use (s260-exp-valid-and-fault-share-the-raw-response-registers
            (:instance s260-projected-circuit-denotes
              (outputs (s260-exp-paths '("response_valid_o" "response_fault_o")))
              (inputs (s260-exp-paths (s260-exp-observed-state-names)))
              (locals (s260-exp-observed-state-names)) (exprs (s260-exp-observed-status-expressions))
              (table (s260-rom-probe-table)) (pins nil)
              (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed)))
            (:instance s260-promoted-rom-inputs
              (paths (s260-exp-paths (s260-exp-observed-state-names))) (level 0) (rst (car pins)) (rx (cadr pins)))
            (:instance s260-rom-table-shares-outputs
              (paths (s260-exp-paths '("response_valid_o" "response_fault_o")))
              (env (s260-driving-env prior 0 (car pins) (cadr pins) fixed))))
           :in-theory (union-theories '(s260-instrumented-rise s260-binding-agrees-p
                                       mv-nth (:e zp) (:e car) (:e cdr) car-cons cdr-cons
                                       (:e s260-exp-paths) (:e s260-exp-observed-state-names)
                                       (:e s260-rom-contact-list-p) (:e s260-projected-paths-known-p)
                                       (:e s260-instrumented-ports))
                                     (theory 'minimal-theory)))))

(defund s260-exp-range-with-one-bit-response-controls ()
  (svex-compose (s260-exp-range-flag-expression)
     '(("bad-request-index" concat 1 "bad-request-index" 0)
       ("invalid-old-encoding" concat 1 "invalid-old-encoding" 0)
       ("response_valid_q" concat 1 "response_valid_q" 0))))

(defthmd s260-the-range-form-uses-one-bit-response-controls
  (s260-four-state-equal-p (s260-exp-range-flag-expression) (s260-exp-range-with-one-bit-response-controls))
  :hints (("Goal" :in-theory (union-theories '((:e s260-four-state-equal-p)
                                       (:e s260-exp-range-flag-expression)
                                       (:e s260-exp-range-with-one-bit-response-controls))
                                     (theory 'minimal-theory)))))

(defthmd s260-clear-response-fault-implies-no-old-encoding-error
  (implies (equal (4vec-bitand 1 (4vec-bitor (4vec-concat 1 index-fault 0)
                                            (4vec-concat 1 invalid 0))) 0)
           (equal (4vec-concat 1 invalid 0) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 4vec-bitor 4vec-concat
                   3vec-bitand 3vec-bitor 3vec-fix 4vec 4vec-fix 4vec->upper 4vec->lower
                   2vec-p 2vec->val 2vec)
           :do-not-induct t)))

(defthmd s260-exp-observed-status-with-a-valid-fault-free-response
  (b* ((outs (svexlist-eval (s260-exp-observed-status-expressions) env))
       (invalid (svex-eval (s260-exp-prior-invalid-encoding-expression) env)))
    (and (equal (car outs) (4vec-concat 1 (svex-env-lookup "response_valid_q" env) 0))
         (implies (and (equal (car outs) 1) (equal (cadr outs) 0))
                  (equal (4vec-concat 1 invalid 0) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-clear-response-fault-implies-no-old-encoding-error
                   (index-fault (svex-env-lookup "response_index_fault_q" env))
                   (invalid (svex-eval (s260-exp-prior-invalid-encoding-expression) env))))
           :in-theory (e/d (s260-exp-observed-status-expressions svexlist-eval svex-eval svex-apply
                             svex-kind svex-var->name svex-call->args svex-call->fn)
                            (svex-env-lookup s260-exp-prior-invalid-encoding-expression
                             4vec-bitand 4vec-bitor 4vec-concat))
           :do-not-induct t)))
