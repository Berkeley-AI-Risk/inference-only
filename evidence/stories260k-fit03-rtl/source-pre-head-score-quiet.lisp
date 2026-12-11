(in-package "SV")
(include-book "source-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defconst *s03-score-write-only-expression* (list (car *s03-score-port-expressions*)))

(local (defthmd s03-the-three-retirement-contacts-are-sufficient-for-the-physical-score-write-strobe
  (s03-pre-probe-cut-p *s03-score-contact-input-keys* *s03-core-score-contacts*
                       '("score_write") *s03-score-write-only-expression*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-any-defined-nonfinish-program-counter-forces-the-score-strobe-low
  (let ((pc (svex-env-lookup "pc" inputs)))
    (implies (and (integerp pc) (not (equal pc 99)))
      (equal (svexlist-eval *s03-score-write-only-expression* inputs) '(0))))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name
                            svex-call->fn svex-call->args svex-apply 4vec-== 4vec-bitand
                            3vec-== 3vec-bitand 3vec-fix 3vec-p 3vec-reduction-and 3vec-bitnot 3vec-bitxor
                            4vec 2vec 2vec-p 2vec->val 4vec->upper 4vec->lower)
                           (svex-env-lookup))))))

(local (defthmd s03-the-score-strobe-cut-projects-the-measured-program-counter
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (equal (svex-env-lookup "pc"
              (pairlis$ *s03-score-contact-input-keys* (s03-measured-paths *s03-core-score-contacts* pre)))
           pc))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split
                            4vec-p-of-svex-env-lookup 4vec-fix-of-4vec)
                           (svex-env-lookup))))))

(defthm stories260k-fit03-a-working-core-before-the-final-score-instruction-drives-the-sampler-score-write-low
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99))
      (equal (svex-env-lookup "score_write" pre) 0)))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-three-retirement-contacts-are-sufficient-for-the-physical-score-write-strobe
                 (:instance s03-the-score-strobe-cut-projects-the-measured-program-counter
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-score-contact-input-keys*) (inputs *s03-core-score-contacts*)
                            (outputs '("score_write")) (expressions *s03-score-write-only-expression*))
                 (:instance s03-any-defined-nonfinish-program-counter-forces-the-score-strobe-low
                            (inputs (pairlis$ *s03-score-contact-input-keys*
                                      (s03-measured-paths *s03-core-score-contacts*
                                        (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-measured-paths natp (:e <) (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
