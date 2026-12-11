(in-package "SV")
(include-book "source-sampled-clear-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(defund s03-command-with-nonzero-observation (command checks)
  (svex-call 'bitand
    (list (svex-call '=== (list command 1))
          (svex-call 'bitnot (list (s03-all-zero-expression checks))))))

(local (defthmd s03-a-zero-vector-test-compares-each-complete-four-state-value
  (equal (svex-eval (s03-all-zero-expression checks) env)
         (if (equal (svexlist-eval checks env) (repeat (len checks) 0)) -1 0))
  :hints (("Goal" :induct (len checks)
           :in-theory (e/d (s03-all-zero-expression svex-eval-of-svex-call svex-apply
                            svexlist-eval svex-eval-of-quoted len repeat 4vec-===
                            bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))))))

(local (defthmd s03-an-asserted-command-with-no-conflict-has-only-zero-observations
  (implies (and (equal (svex-eval command env) 1)
                (equal (svex-eval (s03-command-with-nonzero-observation command checks) env) 0))
    (equal (svexlist-eval checks env) (repeat (len checks) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-command-with-nonzero-observation svex-eval-of-svex-call
                            svex-apply svexlist-eval svex-eval-of-quoted 4vec-bitnot
                            s03-a-zero-vector-test-compares-each-complete-four-state-value)
                           (svex-eval))))))

(defthmd s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
  (implies (and (equal (svex-eval command env) 1)
                (s260-checked-equality-p (s03-command-with-nonzero-observation command checks) 0 proof))
    (equal (svexlist-eval checks env) (repeat (len checks) 0)))
  :hints (("Goal"
           :use (s03-an-asserted-command-with-no-conflict-has-only-zero-observations
                 (:instance s260-lrat-svex-equality (a (s03-command-with-nonzero-observation command checks)) (b 0)))
           :in-theory (union-theories '(svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
