(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defund s03-all-zero-expression (expressions)
  (if (endp expressions) -1
    (svex-call 'bitand
      (list (svex-call '=== (list (car expressions) 0))
            (s03-all-zero-expression (cdr expressions))))))

(defconst *s03-clear-guard-expression* (car (s03-work-low-equations '("clear"))))

; Case equality distinguishes a defined zero from X or Z on both phases.
(defund s03-clear-with-nonzero-observation (expressions)
  (svex-call 'bitand
    (list (svex-call '=== (list *s03-clear-guard-expression* 1))
          (svex-call 'bitnot (list (s03-all-zero-expression expressions))))))

(local (defthmd s03-the-all-zero-expression-decides-whether-every-four-state-value-is-zero
  (equal (svex-eval (s03-all-zero-expression expressions) env)
         (if (equal (svexlist-eval expressions env) (repeat (len expressions) 0)) -1 0))
  :hints (("Goal" :induct (len expressions)
           :in-theory (e/d (s03-all-zero-expression svex-eval-of-svex-call svex-apply
                            svexlist-eval svex-eval-of-quoted len repeat 4vec-===
                            bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))))))

(local (defthmd s03-the-clear-probe-is-the-value-of-the-checked-guard
  (equal (s260-pin "clear" (mv-nth 1 (s03-work-edge env)))
         (svex-eval *s03-clear-guard-expression* env))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("clear"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-verified-clear-conflict-value-means-that-the-output-words-are-zero
  (implies (and (equal (svex-eval *s03-clear-guard-expression* env) 1)
                (equal (svex-eval (s03-clear-with-nonzero-observation expressions) env) 0))
    (equal (svexlist-eval expressions env) (repeat (len expressions) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-clear-with-nonzero-observation svex-eval-of-svex-call
                            svex-apply svexlist-eval svex-eval-of-quoted 4vec-bitnot
                            s03-the-all-zero-expression-decides-whether-every-four-state-value-is-zero)
                           (svex-eval))))))

(defthmd s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
  (implies (and (equal (s260-pin "clear" (mv-nth 1 (s03-work-edge env))) 1)
                (s260-checked-equality-p (s03-clear-with-nonzero-observation expressions) 0 proof))
    (equal (svexlist-eval expressions env) (repeat (len expressions) 0)))
  :hints (("Goal"
           :use (s03-the-clear-probe-is-the-value-of-the-checked-guard
                 s03-a-verified-clear-conflict-value-means-that-the-output-words-are-zero
                 (:instance s260-lrat-svex-equality (a (s03-clear-with-nonzero-observation expressions)) (b 0)))
           :in-theory (union-theories '(svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
