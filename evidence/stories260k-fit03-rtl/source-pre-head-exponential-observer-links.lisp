(in-package "SV")
(include-book "source-pre-head-exponential-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defconst *s03-exponential-observed-request-paths*
  '(("core" "exponential" . "request_valid_i") ("core" "exponential" . "index_i"))))
(local (defconst *s03-exponential-ordered-probe-equations*
  (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*)))
(local (defconst *s03-exponential-observer-request-equations*
  (s03-lookup-equations (s03-output-keys *s03-exponential-observed-request-paths*)
                         *s03-exponential-ordered-probe-equations*)))
(local (defconst *s03-exponential-observer-value-key*
  (make-svar :name '("core" "exponential" . "value_o"))))
(local (defconst *s03-exponential-parent-value-key*
  (make-svar :name '("core" . "exp_value"))))
(local (defconst *s03-exponential-observer-value-equation*
  (svex-lookup *s03-exponential-observer-value-key* *s03-exponential-ordered-probe-equations*)))
(local (defconst *s03-exponential-parent-value-equation*
  (svex-lookup *s03-exponential-parent-value-key* *s03-work-probe-equations*)))

(local (defthmd s03-the-ordered-exponential-observer-uses-the-checked-input-probe-equations
  (and (s03-known-measured-paths-p *s03-exponential-observed-request-paths*
                                    *s03-exponential-ordered-probe-equations*)
       (s03-four-state-list-equal-p (s03-lookup-equations (s03-output-keys *s03-exponential-observed-request-paths*)
                                     *s03-exponential-probe-equations*)
              *s03-exponential-observer-request-equations*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-output-keys)
                                        (:e s03-lookup-equations) (:e s03-four-state-list-equal-p) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-probe-clock-substitution-denotes-the-bound-clock
  (equal (svexlist-eval (s03-compose-sampler-fields keys equations bindings) env)
         (svexlist-eval (s03-lookup-equations keys equations)
                        (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-observer-low-clock-binding-denotes-the-literal-clock
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-the-composed-exponential-request-probes-evaluate-at-the-low-clock
  (equal (svexlist-eval (s03-exponential-pre-equations *s03-exponential-observed-request-paths*) env)
         (svexlist-eval *s03-exponential-observer-request-equations* (acons "clk" 0 env)))
  :hints (("Goal"
           :use (s03-the-ordered-exponential-observer-uses-the-checked-input-probe-equations
                 s03-the-exponential-observer-low-clock-binding-denotes-the-literal-clock
                 (:instance s03-the-exponential-probe-clock-substitution-denotes-the-bound-clock
                            (keys (s03-output-keys *s03-exponential-observed-request-paths*))
                            (equations *s03-exponential-probe-equations*) (bindings *s03-low-clock*))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-lookup-equations (s03-output-keys *s03-exponential-observed-request-paths*)
                                                       *s03-exponential-probe-equations*))
                            (ys *s03-exponential-observer-request-equations*)
                            (env (acons "clk" 0 env))))
           :in-theory (union-theories '(s03-exponential-pre-equations acons binary-append
                                        car-cons cdr-cons (:e s03-output-keys) (:e s03-lookup-equations))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-two-exponential-input-values-use-the-observed-request-paths
  (equal (list (car (s03-physical-exp-input-values env)) (cadr (s03-physical-exp-input-values env)))
         (svexlist-eval (s03-exponential-pre-equations *s03-exponential-observed-request-paths*) env))
  :hints (("Goal"
           :use ((:instance s03-the-exponential-probe-clock-substitution-denotes-the-bound-clock
                            (keys (s03-output-keys *s03-physical-exp-input-paths*))
                            (equations *s03-exponential-probe-equations*) (bindings *s03-low-clock*))
                 (:instance s03-the-exponential-probe-clock-substitution-denotes-the-bound-clock
                            (keys (s03-output-keys *s03-exponential-observed-request-paths*))
                            (equations *s03-exponential-probe-equations*) (bindings *s03-low-clock*)))
           :in-theory (union-theories '(s03-physical-exp-input-values s03-exponential-pre-equations
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-output-keys) (:e s03-lookup-equations) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-two-ordered-exponential-request-contacts-are-the-first-two-physical-inputs
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (words (s03-physical-exp-input-values env)))
    (equal (s03-measured-paths *s03-exponential-observed-request-paths* observed-pre)
           (list (car words) (cadr words))))
  :hints (("Goal"
           :use (s03-the-composed-exponential-request-probes-evaluate-at-the-low-clock
                 s03-the-first-two-exponential-input-values-use-the-observed-request-paths
                 s03-the-ordered-exponential-observer-uses-the-checked-input-probe-equations
                 (:instance svex-alist-eval-of-append
                            (a *s03-extra-core-effect-probe-equations*) (b *s03-work-probe-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-measured-paths-denote
                            (paths *s03-exponential-observed-request-paths*)
                            (equations *s03-exponential-ordered-probe-equations*)
                            (env (acons "clk" 0 env))))
           :in-theory (union-theories '(s03-work-edge s03-core-effect-probe-pair
                                        (:e s03-lookup-equations) (:e s03-output-keys)
                                        mv-nth car-cons cdr-cons (:e zp) (:e append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-ordered-exponential-observer-reads-the-measured-request-and-index
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (words (s03-physical-exp-input-values env)))
    (and (equal (s260-pin '("core" "exponential" . "request_valid_i") observed-pre) (car words))
         (equal (s260-pin '("core" "exponential" . "index_i") observed-pre) (cadr words))))
  :hints (("Goal"
           :use s03-the-two-ordered-exponential-request-contacts-are-the-first-two-physical-inputs
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        (:e svar) (:e endp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthm s03-the-checked-exponential-output-is-the-value-in-the-ordered-observer
  (and (consp *s03-exponential-observer-value-equation*)
       (consp *s03-exponential-parent-value-equation*)
       (s03-four-state-equal-p *s03-exponential-observer-value-equation*
                               *s03-exponential-parent-value-equation*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-equal-p) (:e consp))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthmd s03-the-ordered-exponential-observer-reads-the-measured-response-word
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-pin '("core" "exponential" . "value_o") observed-post)
           (s03-head-contact "exp_value" post)))
  :hints (("Goal"
           :use (s03-the-checked-exponential-output-is-the-value-in-the-ordered-observer
                 (:instance svex-alist-eval-of-append
                            (a *s03-extra-core-effect-probe-equations*) (b *s03-work-probe-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-four-state-equal-denotes
                            (a *s03-exponential-observer-value-equation*)
                            (b *s03-exponential-parent-value-equation*)
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-work-edge s03-core-effect-probe-pair s03-head-contact
                                        s03-measured-paths s260-pin svex-env-lookup-of-append
                                        svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth (:e zp) (:e endp) (:e append) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
