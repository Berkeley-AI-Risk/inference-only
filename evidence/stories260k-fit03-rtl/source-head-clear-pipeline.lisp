(in-package "SV")
(include-book "source-head-clear-operand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-clear-copy-issue-bindings* '(("issue" . 1) ("multiply" . 0) ("op" . 0) ("arg0" . 0)))
(defconst *s03-clear-copy-hold-bindings* '(("issue" . 0) ("simple_value" . 0)))
(defconst *s03-clear-mux-bindings* '(("op" . 0) ("simple_value" . 0)))

(local (defthmd s03-specialized-copy-equations-evaluate-with-the-installed-bindings
  (equal (svexlist-eval (s03-specialize-logit-operands equations bindings) env)
         (svexlist-eval equations (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-copy-and-result-mux-cuts-specialize-to-zero
  (and (equal (s03-specialize-logit-operands (s260-pipeline-eqs :simple) *s03-clear-copy-issue-bindings*) '(0))
       (equal (s03-specialize-logit-operands (s260-pipeline-eqs :simple) *s03-clear-copy-hold-bindings*) '(0))
       (equal (s03-specialize-logit-operands (s260-pipeline-eqs :result) *s03-clear-mux-bindings*) '(0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s260-pipeline-eqs))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-specialized-zero-word-evaluates-to-zero
  (equal (svexlist-eval '(0) env) '(0))
  :hints (("Goal" :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil
                                              svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-literal-copy-bindings-preserves-their-names-and-words
  (and (equal (svex-alist-eval *s03-clear-copy-issue-bindings* env) *s03-clear-copy-issue-bindings*)
       (equal (svex-alist-eval *s03-clear-copy-hold-bindings* env) *s03-clear-copy-hold-bindings*)
       (equal (svex-alist-eval *s03-clear-mux-bindings* env) *s03-clear-mux-bindings*))
  :hints (("Goal"
           :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zero-copy-issue-hold-and-result-follow-the-checked-equations
  (and (equal (svexlist-eval (s260-pipeline-eqs :simple) (append *s03-clear-copy-issue-bindings* env)) '(0))
       (equal (svexlist-eval (s260-pipeline-eqs :simple) (append *s03-clear-copy-hold-bindings* env)) '(0))
       (equal (svexlist-eval (s260-pipeline-eqs :result) (append *s03-clear-mux-bindings* env)) '(0)))
  :hints (("Goal"
           :use (s03-the-compiled-copy-and-result-mux-cuts-specialize-to-zero
                 s03-evaluating-literal-copy-bindings-preserves-their-names-and-words
                 (:instance s03-specialized-copy-equations-evaluate-with-the-installed-bindings
                            (equations (s260-pipeline-eqs :simple)) (bindings *s03-clear-copy-issue-bindings*))
                 (:instance s03-specialized-copy-equations-evaluate-with-the-installed-bindings
                            (equations (s260-pipeline-eqs :simple)) (bindings *s03-clear-copy-hold-bindings*))
                 (:instance s03-specialized-copy-equations-evaluate-with-the-installed-bindings
                            (equations (s260-pipeline-eqs :result)) (bindings *s03-clear-mux-bindings*)))
           :in-theory (union-theories '((:e s03-specialize-logit-operands) (:e s260-pipeline-eqs)
                                        (:e svex-alist-eval) s03-the-specialized-zero-word-evaluates-to-zero)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-installing-one-known-copy-cut-field-keeps-the-same-environment-values
  (implies (svar-p name)
    (svex-envs-similar (cons (cons name (svex-env-lookup name env)) env) env))
  :hints (("Goal"
           :expand ((svex-envs-similar (cons (cons name (svex-env-lookup name env)) env) env))
           :in-theory (e/d (svex-env-lookup-of-cons-split) (svex-envs-similar svex-envs-similar-necc))))))

(local (defthmd s03-installing-a-redundant-copy-field-does-not-change-any-equation
  (implies (and (4vec-p value) (svar-p name) (equal (svex-env-lookup name env) value))
    (equal (svexlist-eval equations (cons (cons name value) env)) (svexlist-eval equations env)))
  :hints (("Goal"
           :use (s03-installing-one-known-copy-cut-field-keeps-the-same-environment-values
                 (:instance svexlist-eval-env-congruence (x equations) (env (cons (cons name value) env)) (env2 env)))
           :do-not '(preprocess)
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-installing-the-known-copy-cut-fields-retains-the-driven-zero
  (and (implies (and (equal (svex-env-lookup "issue" env) 1) (equal (svex-env-lookup "multiply" env) 0)
                     (equal (svex-env-lookup "op" env) 0) (equal (svex-env-lookup "arg0" env) 0))
           (equal (svexlist-eval (s260-pipeline-eqs :simple) env) '(0)))
       (implies (and (equal (svex-env-lookup "issue" env) 0) (equal (svex-env-lookup "simple_value" env) 0))
           (equal (svexlist-eval (s260-pipeline-eqs :simple) env) '(0)))
       (implies (and (equal (svex-env-lookup "op" env) 0) (equal (svex-env-lookup "simple_value" env) 0))
           (equal (svexlist-eval (s260-pipeline-eqs :result) env) '(0))))
  :hints (("Goal"
           :use (s03-zero-copy-issue-hold-and-result-follow-the-checked-equations)
           :in-theory (union-theories '(s03-installing-a-redundant-copy-field-does-not-change-any-equation
                                        svex-env-lookup-of-cons-split (:e 4vec-p) (:e svar-p)
                                        (:e svar-fix) binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-zero-clear-copy-issues-holds-and-drives-the-measured-result-word
  (b* (((mv & pre post) (s03-work-edge env)))
    (and (implies (and (equal (s03-head-contact "issue" pre) 1) (equal (s03-head-contact "multiply" pre) 0)
                       (equal (s03-head-contact "op" pre) 0) (equal (s03-head-contact "arg0" pre) 0))
           (equal (s03-head-contact "simple_value" post) 0))
         (implies (and (equal (s03-head-contact "issue" pre) 0) (equal (s03-head-contact "simple_value" pre) 0))
           (equal (s03-head-contact "simple_value" post) 0))
         (implies (and (equal (s03-head-contact "op" pre) 0) (equal (s03-head-contact "simple_value" pre) 0))
           (equal (s03-head-contact "result" pre) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations (group :simple))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations (group :result))
                 (:instance s03-installing-the-known-copy-cut-fields-retains-the-driven-zero
                            (env (pairlis$ (s260-pipeline-input-fields :simple)
                                           (s03-measured-paths (s260-pipeline-inputs :simple) (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-installing-the-known-copy-cut-fields-retains-the-driven-zero
                            (env (pairlis$ (s260-pipeline-input-fields :result)
                                           (s03-measured-paths (s260-pipeline-inputs :result) (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (e/d (s260-pipeline-values s03-measured-paths s03-head-contact
                            svex-env-lookup-of-cons-split
                            (:e s260-pipeline-input-fields) (:e s260-pipeline-inputs) (:e s260-pipeline-outputs))
                           (s03-work-edge svexlist-eval svex-eval svex-env-lookup s260-pipeline-eqs))))
  :rule-classes nil)
