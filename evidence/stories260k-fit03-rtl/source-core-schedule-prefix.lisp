(in-package "SV")
(include-book "source-core-cut-semantics"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defun s03-core-schedule-variants-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err data state moddb)
      (with-local-stobj aliases
        (mv-let (err data state moddb aliases)
          (b* (((mv err sampled & state moddb aliases) (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
               ((when err) (mv err nil state moddb aliases))
               ((mv err greedy & state moddb aliases) (s03-flatten-source-core *s03-fit14-loadconfig* state moddb aliases))
               ((when err) (mv err nil state moddb aliases))
               (data (list (s03-lookup-equations *s03-core-controller-cut* sampled)
                           (s03-lookup-equations *s03-core-controller-cut* greedy))))
            (mv nil data state moddb aliases))
          (mv err data state moddb)))
      (if err
          (er soft 's03-core-schedule-variants-event "Could not read both source core controllers: ~x0" err)
        (value (list 'defconst '*s03-source-controller-variants* (kwote data)))))))

(make-event (s03-core-schedule-variants-event state))

(defconst *s03-old-core-pc-key* (make-svar :name "pc" :delay 1))

(defund s03-source-controller-at-pc (exprs pc)
  (let ((override (list (cons *s03-old-core-pc-key* pc))))
    (with-fast-alist override
      (svexlist-rewrite-top (svexlist-compose exprs override)))))

(defund s03-source-controller-matches-at-pc (pc)
  (s03-core-probe-miters-pass-p
    (s03-source-controller-at-pc (car *s03-source-controller-variants*) pc)
    (s03-source-controller-at-pc (cadr *s03-source-controller-variants*) pc)))

(defun s03-source-controller-matches-below-pc (count)
  (if (zp count) t
    (and (s03-source-controller-matches-at-pc (1- count))
         (s03-source-controller-matches-below-pc (1- count)))))

(local (defthmd s03-the-sampled-and-greedy-controller-equations-agree-at-each-pc-before-the-sampler-handoff
  (s03-source-controller-matches-below-pc 99)
  :hints (("Goal" :in-theory (union-theories '((:e s03-source-controller-matches-below-pc))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-each-defined-pc-in-the-prefix-satisfies-the-comparison
  (implies (and (natp pc) (natp count) (< pc count) (s03-source-controller-matches-below-pc count))
    (s03-source-controller-matches-at-pc pc))
  :hints (("Goal"
           :induct (s03-source-controller-matches-below-pc count)
           :in-theory (disable s03-source-controller-matches-at-pc)))))

(local (defthmd s03-a-natural-program-counter-override-evaluates-to-itself
  (implies (natp pc)
    (equal (svex-alist-eval (list (cons *s03-old-core-pc-key* pc)) env)
           (list (cons *s03-old-core-pc-key* pc))))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux svex-eval svex-kind svex-quote->val natp 4vec-p-when-integerp 4vec-fix-of-4vec)))))

(local (defthmd s03-a-measured-pc-can-be-repeated-without-altering-the-source-environment
  (implies (equal (svex-env-lookup *s03-old-core-pc-key* env) pc)
    (svex-envs-agree keys (acons *s03-old-core-pc-key* pc env) env))
  :hints (("Goal" :in-theory (enable svex-envs-agree-by-witness svex-env-lookup-of-cons-split)))))

(defthmd s03-specializing-a-defined-delayed-pc-preserves-evaluation
  (implies (and (natp pc) (equal (svex-env-lookup *s03-old-core-pc-key* env) pc))
    (equal (svexlist-eval (s03-source-controller-at-pc exprs pc) env)
           (svexlist-eval exprs env)))
  :hints (("Goal"
           :use (s03-a-natural-program-counter-override-evaluates-to-itself
                 (:instance s03-a-measured-pc-can-be-repeated-without-altering-the-source-environment
                            (keys (svexlist-vars exprs)))
                 (:instance svexlist-eval-when-envs-agree
                            (x exprs) (env1 (acons *s03-old-core-pc-key* pc env)) (env2 env)))
           :in-theory (union-theories '(s03-source-controller-at-pc svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose return-last acons binary-append
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-core-controller-drivers-agree-with-fit14-before-the-final-logit-mac-block
  (let ((pc (svex-env-lookup *s03-old-core-pc-key* env)))
    (implies (and (natp pc) (< pc 99))
      (equal (svexlist-eval (car *s03-source-controller-variants*) env)
             (svexlist-eval (cadr *s03-source-controller-variants*) env))))
  :hints (("Goal"
           :use (s03-the-sampled-and-greedy-controller-equations-agree-at-each-pc-before-the-sampler-handoff
                 (:instance s03-each-defined-pc-in-the-prefix-satisfies-the-comparison
                            (count 99) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-source-controller-at-pc (car *s03-source-controller-variants*)
                                                             (svex-env-lookup *s03-old-core-pc-key* env)))
                            (ys (s03-source-controller-at-pc (cadr *s03-source-controller-variants*)
                                                             (svex-env-lookup *s03-old-core-pc-key* env))))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (car *s03-source-controller-variants*)) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (cadr *s03-source-controller-variants*)) (pc (svex-env-lookup *s03-old-core-pc-key* env))))
           :in-theory (union-theories '(s03-source-controller-matches-at-pc (:e <) (:e natp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
