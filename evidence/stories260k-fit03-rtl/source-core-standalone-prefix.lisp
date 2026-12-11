(in-package "SV")
(include-book "source-core-schedule-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-closed-standalone-next-words (sampled)
  (strip-cdrs (s03-core-actual-shared-table sampled t)))

(defund s03-closed-standalone-variant-matches-at-pc (pc)
  (equal (s03-source-controller-at-pc (s03-closed-standalone-next-words t) pc)
         (s03-source-controller-at-pc (s03-closed-standalone-next-words nil) pc)))

(defun s03-closed-standalone-variants-match-below-pc (count)
  (if (zp count) t
    (and (s03-closed-standalone-variant-matches-at-pc (1- count))
         (s03-closed-standalone-variants-match-below-pc (1- count)))))

(local (defthmd s03-the-closed-standalone-cores-have-the-same-saved-state-equations-before-pc99
  (s03-closed-standalone-variants-match-below-pc 99)
  :hints (("Goal" :in-theory (union-theories '((:e s03-closed-standalone-variants-match-below-pc))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-a-defined-pre-head-pc-selects-one-of-the-checked-core-transitions
  (implies (and (natp pc) (natp count) (< pc count)
                (s03-closed-standalone-variants-match-below-pc count))
    (s03-closed-standalone-variant-matches-at-pc pc))
  :hints (("Goal" :induct (s03-closed-standalone-variants-match-below-pc count)
           :in-theory (disable s03-closed-standalone-variant-matches-at-pc)))))

(defthm stories260k-fit03-both-standalone-source-cores-have-identical-next-words-before-the-final-logit-block
  (let ((pc (svex-env-lookup *s03-old-core-pc-key* env)))
    (implies (and (natp pc) (< pc 99))
      (equal (svexlist-eval (s03-closed-standalone-next-words t) env)
             (svexlist-eval (s03-closed-standalone-next-words nil) env))))
  :hints (("Goal"
           :use (s03-the-closed-standalone-cores-have-the-same-saved-state-equations-before-pc99
                 (:instance s03-a-defined-pre-head-pc-selects-one-of-the-checked-core-transitions
                            (count 99) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (s03-closed-standalone-next-words t)) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (s03-closed-standalone-next-words nil)) (pc (svex-env-lookup *s03-old-core-pc-key* env))))
           :in-theory (union-theories '(s03-closed-standalone-variant-matches-at-pc (:e <) (:e natp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
