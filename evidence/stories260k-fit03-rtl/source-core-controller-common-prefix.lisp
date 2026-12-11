(in-package "SV")
(include-book "source-core-cut-semantics"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defconst *s03-standalone-core-saved-pc* (make-svar :name "pc" :delay 1))

(local (defund s03-core-controller-expressions-at-pc (sampled pc)
  (s260-specialize-expressions (svex-alist-vals (s03-core-controller-table sampled))
                               (list (cons *s03-standalone-core-saved-pc* pc)))))

(local (defund s03-core-controller-prefix-row-check-p (pc)
  (s03-core-probe-miters-pass-p (s03-core-controller-expressions-at-pc t pc)
                               (s03-core-controller-expressions-at-pc nil pc))))

(local (defun s03-core-controller-prefix-check-p (count)
  (if (zp count) t
    (and (s03-core-controller-prefix-row-check-p (1- count))
         (s03-core-controller-prefix-check-p (1- count))))))

; PC 99 is the sampled head's last instruction. Its successor differs.
(local (defthmd s03-the-first-99-compiled-controller-rows-have-matching-four-state-expressions
  (and (equal (svex-alist-keys (s03-core-controller-table t))
              (svex-alist-keys (s03-core-controller-table nil)))
       (s03-core-controller-prefix-check-p 99))
  :hints (("Goal"
           :in-theory (union-theories '((:e svex-alist-keys) (:e s03-core-controller-table)
                                        (:e s03-core-controller-prefix-check-p) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-finite-controller-prefix-check-covers-the-current-pc
  (implies (and (natp pc) (< pc (nfix count)) (s03-core-controller-prefix-check-p count))
    (s03-core-controller-prefix-row-check-p pc))
  :hints (("Goal"
           :induct (s03-core-controller-prefix-check-p count)
           :in-theory (e/d (s03-core-controller-prefix-check-p)
                           (s03-core-controller-prefix-row-check-p (:e s03-core-controller-prefix-row-check-p)))))))

(local (defthmd s03-the-selected-controller-literal-agrees-with-the-saved-pc-word
  (implies (and (natp pc) (equal (svex-env-lookup *s03-standalone-core-saved-pc* env) pc))
    (s260-binding-agrees-p (list (cons *s03-standalone-core-saved-pc* pc)) env))
  :hints (("Goal"
           :in-theory (e/d (s260-binding-agrees-p svex-eval svex-kind svex-quote->val 4vec-fix)
                           (svex-env-lookup))))))

(local (defthmd s03-a-compiled-controller-table-evaluation-pairs-the-keys-with-their-evaluated-words
  (equal (svex-alist-eval x env)
         (pairlis$ (svex-alist-keys x) (svexlist-eval (svex-alist-vals x) env)))
  :hints (("Goal"
           :induct (svex-alist-eval x env)
           :in-theory (enable svex-alist-vals svex-alist-keys svexlist-eval svex-alist-eval)))))

(defthm stories260k-fit03-the-compiled-controllers-agree-on-every-shared-instruction-before-the-sampled-head-retirement
  (implies (and (natp pc) (< pc 99) (equal (svex-env-lookup *s03-standalone-core-saved-pc* env) pc))
    (equal (svex-alist-eval (s03-core-controller-table t) env)
           (svex-alist-eval (s03-core-controller-table nil) env)))
  :hints (("Goal"
           :use (s03-the-first-99-compiled-controller-rows-have-matching-four-state-expressions
                 (:instance s03-the-finite-controller-prefix-check-covers-the-current-pc (count 99))
                 s03-the-selected-controller-literal-agrees-with-the-saved-pc-word
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-core-controller-expressions-at-pc t pc))
                            (ys (s03-core-controller-expressions-at-pc nil pc)))
                 (:instance s260-specialized-expressions-denote
                            (xs (svex-alist-vals (s03-core-controller-table t)))
                            (bindings (list (cons *s03-standalone-core-saved-pc* pc))))
                 (:instance s260-specialized-expressions-denote
                            (xs (svex-alist-vals (s03-core-controller-table nil)))
                            (bindings (list (cons *s03-standalone-core-saved-pc* pc)))))
           :in-theory (union-theories '(s03-core-controller-prefix-row-check-p s03-core-controller-expressions-at-pc
                                        s03-a-compiled-controller-table-evaluation-pairs-the-keys-with-their-evaluated-words
                                        (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-both-standalone-compiled-cores-use-the-same-next-state-equations-before-the-sampled-head-retirement
  (implies (and (natp pc) (< pc 99) (equal (svex-env-lookup *s03-standalone-core-saved-pc* env) pc))
    (equal (svex-alist-eval (s03-core-actual-shared-table t t) env)
           (svex-alist-eval (s03-core-actual-shared-table nil t) env)))
  :hints (("Goal"
           :use (stories260k-fit03-the-compiled-controllers-agree-on-every-shared-instruction-before-the-sampled-head-retirement
                 (:instance stories260k-fit03-compiled-core-datapaths-agree-on-equal-live-inputs
                            (delays t) (sample-env env) (greedy-env env)))
           :in-theory (union-theories '(svex-envs-agree-witness-self) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
