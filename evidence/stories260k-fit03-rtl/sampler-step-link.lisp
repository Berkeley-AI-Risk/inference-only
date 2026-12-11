(in-package "SV")
(include-book "sampler-generator"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-sampler-clock-env (env)
  (let ((low-state (svex-alist-eval (cadr *s03-source-sampler-tables*)
                                    (acons "clk" 0 env))))
    (acons "clk" 1 (append low-state env))))

(local (defthm s03-evaluate-literal-low-clock
  (equal (svex-alist-eval '(("clk" . 0)) env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-evaluate-low-phase-substitution
  (equal (svex-alist-eval *s03-low-sampler-equations* env)
         (svex-alist-eval (cadr *s03-source-sampler-tables*) (acons "clk" 0 env)))
  :hints (("Goal" :use ((:instance svex-alist-eval-of-svex-compose
                                    (x (cadr *s03-source-sampler-tables*))
                                    (subst *s03-low-clock*)))
           :in-theory (union-theories
                       '(s03-evaluate-literal-low-clock acons binary-append (:e svex-alist-compose))
                       (theory 'minimal-theory))))))

(local (defthm s03-svex-alist-evaluation-prefixes-the-known-clock
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluate-rising-state-substitution
  (equal (append (svex-alist-eval *s03-rising-state-substitution* env) env)
         (s03-sampler-clock-env env))
  :hints (("Goal" :use (s03-evaluate-low-phase-substitution
                         (:instance s03-svex-alist-evaluation-prefixes-the-known-clock
                                    (updates *s03-low-sampler-equations*)))
           :in-theory (e/d (s03-sampler-clock-env)
                           (s03-svex-alist-evaluation-prefixes-the-known-clock
                            svex-alist-eval-of-svex-compose))))))

(defthmd s03-sampler-rising-fields-denote-the-compiled-next-state
  (equal (svexlist-eval (s03-sampler-rising-equations names) env)
         (svexlist-eval
          (s03-lookup-equations (s03-delay-keys names) (cadr *s03-source-sampler-tables*))
          (s03-sampler-clock-env env)))
  :hints (("Goal"
           :use (s03-evaluate-rising-state-substitution)
           :in-theory (enable s03-sampler-rising-equations s03-compose-sampler-fields))))

(defthmd s03-sampler-seed-fields-denote-the-compiled-next-state
  (equal (s03-sampler-seed-state
          (svex-alist-eval (cadr *s03-source-sampler-tables*) (s03-sampler-clock-env env)))
         (svexlist-eval *s03-seed-equations* env))
  :hints (("Goal"
           :use ((:instance s03-seed-equations-project-source-state (env (s03-sampler-clock-env env)))
                 (:instance s03-sampler-rising-fields-denote-the-compiled-next-state
                            (names *s03-seed-fields*)))
           :in-theory (disable s03-sampler-seed-state s03-sampler-clock-env
                               s03-sampler-rising-equations))))
