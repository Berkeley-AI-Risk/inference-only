(in-package "SV")

(include-book "source-exponential-range-equations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; An exponential sample is safe when range and response fault are both
; clear and response-valid is a known bit. Reset and CLEAR establish this
; condition. On the configured source, a released edge with an idle or
; in-range request preserves it. The observations are live RTL pins.

(defund s260-next-exp-valid-and-fault-expressions ()
  (list (nth 2 (s260-exp-edge-forms)) (nth 4 (s260-exp-edge-forms))))

(defthmd s260-exp-valid-and-fault-are-zero-after-reset-clear-or-no-request
  (and (equal (s260-specialize-expressions (s260-next-exp-valid-and-fault-expressions) '(("rst_n" . 0))) '(0 0))
       (equal (s260-specialize-expressions (s260-next-exp-valid-and-fault-expressions) '(("clear_i" . 1))) '(0 0))
       (equal (s260-specialize-expressions (s260-next-exp-valid-and-fault-expressions) '(("request_valid_i" . 0))) '(0 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-specialize-expressions)
                                                (:e s260-next-exp-valid-and-fault-expressions) (:e equal))
                                              (theory 'minimal-theory)))))

(defthmd s260-exp-no-response-conditions-force-zero-valid-and-fault
  (implies (or (s260-binding-agrees-p '(("rst_n" . 0)) env)
               (s260-binding-agrees-p '(("clear_i" . 1)) env)
               (s260-binding-agrees-p '(("request_valid_i" . 0)) env))
           (equal (svexlist-eval (s260-next-exp-valid-and-fault-expressions) env) '(0 0)))
  :hints (("Goal" :use (s260-exp-valid-and-fault-are-zero-after-reset-clear-or-no-request
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-next-exp-valid-and-fault-expressions)) (bindings '(("rst_n" . 0))))
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-next-exp-valid-and-fault-expressions)) (bindings '(("clear_i" . 1))))
                 (:instance s260-specialized-expressions-denote
                   (xs (s260-next-exp-valid-and-fault-expressions)) (bindings '(("request_valid_i" . 0)))))
           :in-theory (union-theories '(svexlist-eval s260-zero-exponential-expression-denotes-zero
                                       (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

; Create the full module-input environment from the actual low sample and the
; fixed trained memory. The fault-only projection uses the same prior word.
(defund s260-exp-edge-env (pre fixed)
  (pairlis$ *s260-exp-names* (s260-rom-values (s260-exp-paths *s260-exp-names*) pre fixed)))

(defund s260-exp-observed-env (pre fixed)
  (pairlis$ (s260-exp-observed-state-names)
            (s260-rom-values (s260-exp-paths (s260-exp-observed-state-names)) pre fixed)))

(defthmd s260-exp-edge-env-selects-the-sampled-control-pins
  (b* ((env (s260-exp-edge-env pre fixed)))
    (and (equal (svex-env-lookup "rst_n" env) (s260-pin '("core" "exponential" . "rst_n") pre))
         (equal (svex-env-lookup "clear_i" env) (s260-pin '("core" "exponential" . "clear_i") pre))
         (equal (svex-env-lookup "request_valid_i" env) (s260-pin '("core" "exponential" . "request_valid_i") pre))
         (equal (svex-env-lookup "index_i" env) (s260-pin '("core" "exponential" . "index_i") pre))
         (equal (svex-env-lookup "range_fault_o" env) (s260-pin '("core" "exponential" . "range_fault_o") pre))))
  :hints (("Goal" :in-theory (enable s260-exp-edge-env s260-rom-values s260-pin svex-env-lookup))))

(defthmd s260-exp-state-observation-and-edge-inputs-share-status-variables
  (svex-envs-agree (s260-exp-observed-state-names)
                   (s260-exp-observed-env pre fixed) (s260-exp-edge-env pre fixed))
  :hints (("Goal" :in-theory (enable s260-exp-observed-state-names s260-exp-observed-env
                                    s260-exp-edge-env s260-rom-values svex-envs-agree svex-env-lookup))))

(defthmd s260-exp-old-invalid-encoding-uses-only-observed-state
  (svex-envs-agree (svex-vars (s260-exp-prior-invalid-encoding-expression))
                   (s260-exp-observed-env pre fixed) (s260-exp-edge-env pre fixed))
  :hints (("Goal" :in-theory (enable s260-exp-observed-state-names s260-exp-observed-env
                                    s260-exp-edge-env s260-rom-values svex-envs-agree svex-env-lookup
                                    (:e s260-exp-prior-invalid-encoding-expression) (:e svex-vars)))))

(defthmd s260-exp-prior-word-invalid-bit-and-valid-q-match-both-environments
  (and (equal (svex-env-lookup "response_valid_q" (s260-exp-observed-env pre fixed))
              (svex-env-lookup "response_valid_q" (s260-exp-edge-env pre fixed)))
       (equal (svex-eval (s260-exp-prior-invalid-encoding-expression) (s260-exp-observed-env pre fixed))
              (svex-eval (s260-exp-prior-invalid-encoding-expression) (s260-exp-edge-env pre fixed))))
  :hints (("Goal" :use (s260-exp-old-invalid-encoding-uses-only-observed-state
                       s260-exp-state-observation-and-edge-inputs-share-status-variables
                       (:instance lookup-when-svex-envs-agree (v "response_valid_q")
                         (vars (s260-exp-observed-state-names))
                         (x (s260-exp-observed-env pre fixed)) (y (s260-exp-edge-env pre fixed)))
                       (:instance svex-eval-when-envs-agree
                         (x (s260-exp-prior-invalid-encoding-expression))
                         (env1 (s260-exp-observed-env pre fixed)) (env2 (s260-exp-edge-env pre fixed))))
           :in-theory (union-theories '((:e s260-exp-observed-state-names) (:e svar-fix) (:e svarlist-fix)
                                       (:e equal) (:e member-equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-an-exponential-output-can-be-evaluated-by-its-position
  (implies (and (natp n) (< n (len xs)))
           (equal (nth n (svexlist-eval xs env)) (svex-eval (nth n xs) env)))
  :hints (("Goal" :induct (nth n xs)
           :in-theory (e/d (svexlist-eval nth len) (svex-eval)))))

(defthmd s260-the-exponential-edge-exposes-six-output-expressions
  (equal (len (s260-exp-edge-forms)) 6)
  :hints (("Goal" :in-theory (union-theories '((:e s260-exp-edge-forms) (:e len) (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-the-exponential-edge-measures-range-valid-and-fault
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed))
       (env (s260-exp-edge-env pre fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)))
             (and (equal (s260-pin '("core" "exponential" . "range_fault_o") post)
                         (svex-eval (nth 5 (s260-exp-edge-forms)) env))
                  (equal (list (s260-pin '("core" "exponential" . "response_valid_o") post)
                               (s260-pin '("core" "exponential" . "response_fault_o") post))
                         (svexlist-eval (s260-next-exp-valid-and-fault-expressions) env)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-exp-edge s260-the-exponential-edge-exposes-six-output-expressions
                 (:instance s260-an-exponential-output-can-be-evaluated-by-its-position
                   (n 5) (xs (s260-exp-edge-forms))
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-an-exponential-output-can-be-evaluated-by-its-position
                   (n 2) (xs (s260-exp-edge-forms))
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-an-exponential-output-can-be-evaluated-by-its-position
                   (n 4) (xs (s260-exp-edge-forms))
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed))))
           :in-theory (union-theories '(s260-exp-edge-env s260-port-values s260-pin s260-next-exp-valid-and-fault-expressions
                                       svexlist-eval nth (:e s260-exp-paths) (:e zp) (:e natp) (:e <) (:e binary-+)
                                       (:e consp) (:e car) (:e cdr) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defund s260-exp-safe-sample-p (sample)
  (and (equal (s260-pin '("core" "exponential" . "range_fault_o") sample) 0)
       (bitp (s260-pin '("core" "exponential" . "response_valid_o") sample))
       (equal (s260-pin '("core" "exponential" . "response_fault_o") sample) 0)))

(defund s260-exp-legal-sampled-request-p (sample)
  (b* ((req (s260-pin '("core" "exponential" . "request_valid_i") sample))
       (idx (s260-pin '("core" "exponential" . "index_i") sample)))
    (and (bitp req) (implies (equal req 1) (and (natp idx) (<= idx 4096))))))

(defund s260-exp-normalized-range-env (env)
  (b* ((combined (s260-exp-range-expression-env env)))
    (list* (cons "bad-request-index" (4vec-concat 1 (svex-env-lookup "bad-request-index" combined) 0))
           (cons "invalid-old-encoding" (4vec-concat 1 (svex-env-lookup "invalid-old-encoding" combined) 0))
           (cons "response_valid_q" (4vec-concat 1 (svex-env-lookup "response_valid_q" combined) 0))
           combined)))

(defthmd s260-exp-low-response-environment
  (equal (append (svex-alist-eval
                  '(("bad-request-index" concat 1 "bad-request-index" 0)
                    ("invalid-old-encoding" concat 1 "invalid-old-encoding" 0)
                    ("response_valid_q" concat 1 "response_valid_q" 0))
                  combined)
                 combined)
         (list* (cons "bad-request-index" (4vec-concat 1 (svex-env-lookup "bad-request-index" combined) 0))
                (cons "invalid-old-encoding" (4vec-concat 1 (svex-env-lookup "invalid-old-encoding" combined) 0))
                (cons "response_valid_q" (4vec-concat 1 (svex-env-lookup "response_valid_q" combined) 0))
                combined))
  :hints (("Goal" :in-theory (e/d (svex-alist-eval svex-eval svexlist-eval svex-apply
                                   svex-kind svex-var->name svex-call->args svex-call->fn)
                                  (svex-env-lookup 4vec-concat))
           :do-not-induct t)))

(defthmd s260-exponential-range-uses-the-normalized-control-bits
  (equal (svex-eval (nth 5 (s260-exp-edge-forms)) env)
         (svex-eval (s260-exp-range-flag-expression) (s260-exp-normalized-range-env env)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exp-range-eval-uses-both-old-error-predicates
                 s260-the-range-form-uses-one-bit-response-controls
                 (:instance s260-four-state-equal-denotes
                   (a (s260-exp-range-flag-expression)) (b (s260-exp-range-with-one-bit-response-controls))
                   (env (s260-exp-range-expression-env env))))
           :in-theory (union-theories '(s260-exp-range-with-one-bit-response-controls
                                       s260-exp-normalized-range-env svex-eval-of-svex-compose
                                       s260-exp-low-response-environment)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-observed-valid-and-fault-bind-prior-encoding
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (env (s260-exp-edge-env pre fixed))
       (valid (s260-pin '("core" "exponential" . "response_valid_o") pre))
       (fault (s260-pin '("core" "exponential" . "response_fault_o") pre)))
    (and (equal (4vec-concat 1 (svex-env-lookup "response_valid_q" env) 0) valid)
         (implies (and (equal valid 1) (equal fault 0))
                  (equal (4vec-concat 1 (svex-eval (s260-exp-prior-invalid-encoding-expression) env) 0) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exp-observed-low-status-denotes-its-registers
                 (:instance s260-exp-prior-word-invalid-bit-and-valid-q-match-both-environments
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-exp-observed-status-with-a-valid-fault-free-response
                   (env (s260-exp-observed-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed))))
           :in-theory (union-theories '(s260-exp-observed-env s260-port-values s260-pin (:e s260-exp-paths)
                                       (:e car) (:e cdr) (:e consp) car-cons cdr-cons cons-equal)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-normalized-range-env-selects-the-one-bit-fields
  (b* ((combined (s260-exp-normalized-range-env env)))
    (and (equal (svex-env-lookup "rst_n" combined) (svex-env-lookup "rst_n" env))
         (equal (svex-env-lookup "clear_i" combined) (svex-env-lookup "clear_i" env))
         (equal (svex-env-lookup "range_fault_o" combined) (svex-env-lookup "range_fault_o" env))
         (equal (svex-env-lookup "request_valid_i" combined) (svex-env-lookup "request_valid_i" env))
         (equal (svex-env-lookup "response_valid_q" combined) (4vec-concat 1 (svex-env-lookup "response_valid_q" env) 0))
         (equal (svex-env-lookup "bad-request-index" combined)
                (4vec-concat 1 (svex-eval (s260-exp-current-bad-index-expression) env) 0))
         (equal (svex-env-lookup "invalid-old-encoding" combined)
                (4vec-concat 1 (svex-eval (s260-exp-prior-invalid-encoding-expression) env) 0))))
  :hints (("Goal" :use (s260-exp-range-env-shares-control-and-exposes-both-error-conditions)
           :in-theory (enable s260-exp-normalized-range-env svex-env-lookup))))

(defthmd s260-an-exp-legal-released-sample-in-the-invariant-binds-a-safe-row
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (env (s260-exp-edge-env pre fixed))
       (normalized (s260-exp-normalized-range-env env))
       (req (s260-pin '("core" "exponential" . "request_valid_i") pre))
       (valid (s260-pin '("core" "exponential" . "response_valid_o") pre)))
    (implies (and (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (s260-exp-safe-sample-p pre) (s260-exp-legal-sampled-request-p pre))
             (s260-binding-agrees-p (s260-exp-safe-range-row req valid) normalized)))
  :hints (("Goal" :cases ((equal (s260-pin '("core" "exponential" . "request_valid_i")
                                         (mv-nth 1 (s260-instrumented-rise prior pins fixed))) 1)
                          (equal (s260-pin '("core" "exponential" . "response_valid_o")
                                         (mv-nth 1 (s260-instrumented-rise prior pins fixed))) 1))
           :use (s260-exp-observed-valid-and-fault-bind-prior-encoding
                 (:instance s260-exp-edge-env-selects-the-sampled-control-pins
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-exp-normalized-range-env-selects-the-one-bit-fields
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-exp-enabling-a-legal-index-does-not-raise-the-index-error
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed))))
           :in-theory (e/d (s260-exp-safe-sample-p s260-exp-legal-sampled-request-p s260-exp-safe-range-row
                            s260-binding-agrees-p)
                           (svex-env-lookup svex-eval s260-exp-edge-env s260-exp-normalized-range-env
                            s260-exp-prior-invalid-encoding-expression s260-exp-current-bad-index-expression
                            s260-instrumented-rise s260-pin))
           :do-not-induct t)))

(defthmd s260-a-safe-released-exponential-request-keeps-range-clear
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (s260-exp-safe-sample-p pre) (s260-exp-legal-sampled-request-p pre))
             (equal (s260-pin '("core" "exponential" . "range_fault_o") post) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-an-exp-legal-released-sample-in-the-invariant-binds-a-safe-row
                 s260-the-exponential-edge-measures-range-valid-and-fault
                 (:instance s260-exponential-range-uses-the-normalized-control-bits
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-exponential-safe-range-row-denotes-zero
                   (req (s260-pin '("core" "exponential" . "request_valid_i")
                                  (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                   (valid (s260-pin '("core" "exponential" . "response_valid_o")
                                    (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                   (env (s260-exp-normalized-range-env
                          (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))))
           :in-theory (union-theories '(s260-exp-safe-sample-p s260-exp-legal-sampled-request-p)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-reset-clear-and-idle-bindings
  (b* ((env (s260-exp-edge-env pre fixed))
       (combined (s260-exp-range-expression-env env)))
    (and (implies (equal (s260-pin '("core" "exponential" . "rst_n") pre) 0)
                  (and (s260-binding-agrees-p '(("rst_n" . 0)) env)
                       (s260-binding-agrees-p '(("rst_n" . 0)) combined)))
         (implies (equal (s260-pin '("core" "exponential" . "clear_i") pre) 1)
                  (and (s260-binding-agrees-p '(("clear_i" . 1)) env)
                       (s260-binding-agrees-p '(("clear_i" . 1)) combined)))
         (implies (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0)
                  (s260-binding-agrees-p '(("request_valid_i" . 0)) env))))
  :hints (("Goal" :use (s260-exp-edge-env-selects-the-sampled-control-pins
                 (:instance s260-exp-range-env-shares-control-and-exposes-both-error-conditions
                   (env (s260-exp-edge-env pre fixed))))
           :in-theory (e/d (s260-binding-agrees-p) (svex-env-lookup s260-pin))
           :do-not-induct t)))

(defthmd s260-an-idle-exponential-edge-clears-valid-and-response-fault
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (or (equal (s260-pin '("core" "exponential" . "rst_n") pre) 0)
                      (equal (s260-pin '("core" "exponential" . "clear_i") pre) 1)
                      (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0)))
             (equal (list (s260-pin '("core" "exponential" . "response_valid_o") post)
                          (s260-pin '("core" "exponential" . "response_fault_o") post))
                    '(0 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-exponential-edge-measures-range-valid-and-fault
                 (:instance s260-exp-reset-clear-and-idle-bindings
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-exp-no-response-conditions-force-zero-valid-and-fault
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed))))
           :in-theory (union-theories '(cons-equal (:e car) (:e cdr)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-exponential-reset-or-clear-establishes-the-safe-sample
  (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (or (equal (s260-pin '("core" "exponential" . "rst_n") pre) 0)
                      (equal (s260-pin '("core" "exponential" . "clear_i") pre) 1)))
             (s260-exp-safe-sample-p post)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-exponential-edge-measures-range-valid-and-fault
                 s260-an-idle-exponential-edge-clears-valid-and-response-fault
                 (:instance s260-exp-reset-clear-and-idle-bindings
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-exp-range-eval-uses-both-old-error-predicates
                   (env (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))
                 (:instance s260-exponential-safe-range-row-denotes-zero
                   (req 0) (valid 0)
                   (env (s260-exp-range-expression-env
                         (s260-exp-edge-env (mv-nth 1 (s260-instrumented-rise prior pins fixed)) fixed)))))
           :in-theory (union-theories '(s260-exp-safe-sample-p cons-equal (:e car) (:e cdr) (:e bitp))
                                     (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-exponential-legal-released-requests-preserve-the-safe-sample
  (b* (((mv & pre post) (s260-instrumented-rise prior pins (s260-source-configuration))))
    (implies (and (4vec-p (car pins)) (4vec-p (cadr pins))
                  (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (s260-exp-safe-sample-p pre)
                  (s260-exp-legal-sampled-request-p pre))
             (s260-exp-safe-sample-p post)))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((equal (s260-pin '("core" "exponential" . "request_valid_i")
                                   (mv-nth 1 (s260-instrumented-rise prior pins (s260-source-configuration)))) 1))
           :use ((:instance s260-a-safe-released-exponential-request-keeps-range-clear
                   (fixed (s260-source-configuration)))
                 (:instance s260-an-idle-exponential-edge-clears-valid-and-response-fault
                   (fixed (s260-source-configuration)))
                 stories260k-rtl-exponential-port-returns-the-trained-entry-at-every-legal-index)
           :in-theory (union-theories '(s260-exp-safe-sample-p s260-exp-legal-sampled-request-p
                                       bitp (:e equal) (:e bitp) cons-equal (:e car) (:e cdr))
                                     (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-rtl-the-safe-exponential-sample-carries-to-the-next-released-edge
  (b* (((mv next & post) (s260-instrumented-rise prior pins fixed))
       (pre (mv-nth 1 (s260-instrumented-rise next (list 1 rx) fixed))))
    (equal (s260-exp-safe-sample-p pre) (s260-exp-safe-sample-p post)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-exponential-response-and-state-reach-the-next-released-sample)
           :in-theory (union-theories '(s260-exp-safe-sample-p s260-port-values s260-pin
                                       (:e s260-exponential-response-carry-paths) (:e endp)
                                       cons-equal (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))))
  :rule-classes nil)
