(in-package "SV")
(include-book "source-pre-head-exponential-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defund s03-exp-valid-fault-expressions ()
  (list (nth 2 (s260-exp-edge-forms)) (nth 4 (s260-exp-edge-forms)))))

(local (defund s03-exp-sticky-expression ()
  (list (nth 5 (s260-exp-edge-forms)))))

(local (defthmd s03-the-extracted-exponential-clock-has-six-response-words
  (equal (len (s260-exp-edge-forms)) 6)
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-exp-edge-forms) (:e len)) (theory 'minimal-theory))))))

(local (defthmd s03-a-valid-index-into-an-expression-vector-evaluates-the-indexed-word
  (implies (and (natp i) (< i (len forms)))
    (equal (nth i (svexlist-eval forms env)) (svex-eval (nth i forms) env)))
  :hints (("Goal" :induct (nth i forms) :in-theory (enable svexlist-eval nth)))))

(local (defthmd s03-the-exponential-response-valid-fault-and-range-project-the-extracted-clock-expressions
  (let ((outputs (s03-exp-response-and-sticky-range (svexlist-eval (s260-exp-edge-forms) env))))
    (and (equal (list (car outputs) (caddr outputs))
                (svexlist-eval (s03-exp-valid-fault-expressions) env))
         (equal (list (cadddr outputs)) (svexlist-eval (s03-exp-sticky-expression) env))))
  :hints (("Goal"
           :use (s03-the-extracted-exponential-clock-has-six-response-words
                 (:instance s03-a-valid-index-into-an-expression-vector-evaluates-the-indexed-word
                            (i 2) (forms (s260-exp-edge-forms)))
                 (:instance s03-a-valid-index-into-an-expression-vector-evaluates-the-indexed-word
                            (i 4) (forms (s260-exp-edge-forms)))
                 (:instance s03-a-valid-index-into-an-expression-vector-evaluates-the-indexed-word
                            (i 5) (forms (s260-exp-edge-forms))))
           :in-theory (union-theories '(s03-exp-valid-fault-expressions s03-exp-sticky-expression
                                        s03-exp-response-and-sticky-range svexlist-eval-of-cons svexlist-eval-nil
                                        car-cons cdr-cons (:e natp) (:e <))
                                      (theory 'minimal-theory))))))

(defconst *s03-exp-idle-range-controls*
  '(("request_valid_i" . 0) ("response_valid_q" . 0) ("range_fault_o" . 0)
    ("rst_n" . 1) ("clear_i" . 0)))

(local (defthmd s03-reset-clear-or-no-request-specialize-valid-and-fault-to-zero
  (and (equal (s260-specialize-expressions (s03-exp-valid-fault-expressions) '(("rst_n" . 0))) '(0 0))
       (equal (s260-specialize-expressions (s03-exp-valid-fault-expressions) '(("clear_i" . 1))) '(0 0))
       (equal (s260-specialize-expressions (s03-exp-valid-fault-expressions) '(("request_valid_i" . 0))) '(0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal) (:e s03-exp-valid-fault-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-reset-clear-or-an-idle-response-without-a-request-specialize-range-to-zero
  (and (equal (s260-specialize-expressions (s03-exp-sticky-expression) '(("rst_n" . 0))) '(0))
       (equal (s260-specialize-expressions (s03-exp-sticky-expression) '(("clear_i" . 1))) '(0))
       (equal (s260-specialize-expressions (s03-exp-sticky-expression) *s03-exp-idle-range-controls*) '(0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal) (:e s03-exp-sticky-expression))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-constant-zero-list-evaluates-to-zero-words
  (and (equal (svexlist-eval '(0) env) '(0)) (equal (svexlist-eval '(0 0) env) '(0 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-kind svex-quote->val)))))

(defthmd s03-the-extracted-exponential-clock-with-no-response-measures-zero-valid-and-fault
  (let ((outputs (s03-exp-response-and-sticky-range (svexlist-eval (s260-exp-edge-forms) env))))
    (implies (or (s260-binding-agrees-p '(("rst_n" . 0)) env)
                 (s260-binding-agrees-p '(("clear_i" . 1)) env)
                 (s260-binding-agrees-p '(("request_valid_i" . 0)) env))
      (and (equal (car outputs) 0) (equal (caddr outputs) 0))))
  :hints (("Goal"
           :use (s03-the-exponential-response-valid-fault-and-range-project-the-extracted-clock-expressions
                 s03-reset-clear-or-no-request-specialize-valid-and-fault-to-zero
                 s03-the-exponential-constant-zero-list-evaluates-to-zero-words
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-valid-fault-expressions)) (bindings '(("rst_n" . 0))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-valid-fault-expressions)) (bindings '(("clear_i" . 1))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-valid-fault-expressions)) (bindings '(("request_valid_i" . 0)))))
           :in-theory (union-theories '(cons-equal (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-extracted-exponential-clock-after-reset-clear-or-a-quiet-bubble-measures-zero-range
  (let ((outputs (s03-exp-response-and-sticky-range (svexlist-eval (s260-exp-edge-forms) env))))
    (implies (or (s260-binding-agrees-p '(("rst_n" . 0)) env)
                 (s260-binding-agrees-p '(("clear_i" . 1)) env)
                 (s260-binding-agrees-p *s03-exp-idle-range-controls* env))
      (equal (cadddr outputs) 0)))
  :hints (("Goal"
           :use (s03-the-exponential-response-valid-fault-and-range-project-the-extracted-clock-expressions
                 s03-reset-clear-or-an-idle-response-without-a-request-specialize-range-to-zero
                 s03-the-exponential-constant-zero-list-evaluates-to-zero-words
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-sticky-expression)) (bindings '(("rst_n" . 0))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-sticky-expression)) (bindings '(("clear_i" . 1))))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-exp-sticky-expression)) (bindings *s03-exp-idle-range-controls*)))
           :in-theory (union-theories '(cons-equal (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-reset-clear-and-no-request-have-the-measured-exponential-valid-fault-and-range-effects
  (b* ((words (s03-physical-exp-input-values env))
       (bindings (pairlis$ *s260-exp-names* words))
       (response (s03-measured-paths *s03-physical-exp-core-paths* (mv-nth 2 (s03-work-edge env))))
       (reset (s260-binding-agrees-p '(("rst_n" . 0)) bindings))
       (clear (s260-binding-agrees-p '(("clear_i" . 1)) bindings)))
    (and (implies (or reset clear (s260-binding-agrees-p '(("request_valid_i" . 0)) bindings))
           (and (equal (car response) 0) (equal (caddr response) 0)))
         (implies (or reset clear (s260-binding-agrees-p *s03-exp-idle-range-controls* bindings))
           (equal (cadddr response) 0))))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-exponential-response-observes-the-checked-lookup-at-the-measured-clock-inputs
                 (:instance s03-the-extracted-exponential-clock-with-no-response-measures-zero-valid-and-fault
                            (env (pairlis$ *s260-exp-names* (s03-physical-exp-input-values env))))
                 (:instance s03-the-extracted-exponential-clock-after-reset-clear-or-a-quiet-bubble-measures-zero-range
                            (env (pairlis$ *s260-exp-names* (s03-physical-exp-input-values env)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
