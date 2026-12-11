(in-package "SV")
(include-book "source-score-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/fsm" :dir :system)

(local (defthmd s03-evaluate-score-contact-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose expressions bindings)) env)
         (svexlist-eval expressions (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(defconst *s03-score-contact-input-keys* '("store" "pc" "jj" "ii" "result"))

(local (defthmd s03-score-contact-bindings-cover-the-expression-dependencies
  (svex-envs-agree (svexlist-vars *s03-score-port-expressions*)
                   (append (pairlis$ *s03-score-contact-input-keys* observed) env)
                   (pairlis$ *s03-score-contact-input-keys* observed))
  :hints (("Goal"
           :in-theory (enable svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-source-score-output-equations-use-the-observed-retirement-record
  (equal (svexlist-eval *s03-score-ports-composed* env)
         (svexlist-eval *s03-score-port-expressions*
           (pairlis$ *s03-score-contact-input-keys*
                     (s03-measured-paths *s03-core-score-contacts* (mv-nth 1 (s03-source-edge env))))))
  :hints (("Goal"
           :use ((:instance s03-evaluate-score-contact-substitution
                            (expressions *s03-score-port-expressions*) (bindings *s03-score-port-cut*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s03-score-contact-input-keys*) (vals (s03-service-low-equations *s03-core-score-contacts*)))
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths *s03-core-score-contacts*))
                 (:instance s03-score-contact-bindings-cover-the-expression-dependencies
                            (observed (s03-measured-paths *s03-core-score-contacts* (mv-nth 1 (s03-source-edge env)))))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-score-port-expressions*)
                            (env1 (append (pairlis$ *s03-score-contact-input-keys*
                                                    (s03-measured-paths *s03-core-score-contacts* (mv-nth 1 (s03-source-edge env)))) env))
                            (env2 (pairlis$ *s03-score-contact-input-keys*
                                            (s03-measured-paths *s03-core-score-contacts* (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '((:e s03-service-low-equations) (:e svexlist-compose) (:e svexlist-rewrite-top)
                                       (:e svexlist-vars) (:e s03-known-measured-paths-p) (:e svarlist-p)
                                       (:e pairlis$) (:e len))
                                      (theory 'minimal-theory))))))

(local (defthm s03-score-contact-retirement-encoding
  (implies (and (bitp store) (unsigned-byte-p 8 pc) (unsigned-byte-p 10 column)
                (unsigned-byte-p 10 row) (unsigned-byte-p 64 result))
    (equal (svexlist-eval *s03-score-port-expressions*
             (pairlis$ *s03-score-contact-input-keys* (list store pc column row result)))
           (list (if (and (equal store 1) (equal pc 99) (equal column 63)) 1 0)
                 (loghead 9 row) (loghead 40 result))))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-kind svex-quote->val svex-var->name svex-call->fn svex-call->args
                            svex-apply svex-env-lookup 4vec-== 4vec-bitand 4vec-concat 4vec-fix 4vec->upper 4vec->lower
                            3vec-bitand 3vec-== 3vec-fix 3vec-p 3vec-reduction-and 3vec-bitnot 3vec-bitxor
                            4vec 2vec 2vec-p 2vec->val bitp)
                           (loghead unsigned-byte-p integer-range-p))))
  :rule-classes nil))

(defthm stories260k-fit03-source-score-pins-carry-the-retiring-logit-word-and-index
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (implies (and (bitp store) (unsigned-byte-p 8 pc) (unsigned-byte-p 10 column)
                  (unsigned-byte-p 10 row) (unsigned-byte-p 64 result)
                  (equal (s03-measured-paths *s03-core-score-contacts* pre) (list store pc column row result)))
      (equal (s03-measured-paths '("score_write" "score_index" "score") pre)
             (list (if (and (equal store 1) (equal pc 99) (equal column 63)) 1 0)
                   (loghead 9 row) (loghead 40 result)))))
  :hints (("Goal"
           :use (stories260k-fit03-source-score-pins-come-from-the-final-logit-retirement
                 s03-source-score-output-equations-use-the-observed-retirement-record
                 s03-score-contact-retirement-encoding
                 (:instance s03-low-equations-denote-the-pre-edge-source-probes (paths '("score_write" "score_index" "score"))))
           :in-theory (union-theories '((:e s03-service-low-equations) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
