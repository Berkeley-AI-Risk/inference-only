(in-package "SV")
(include-book "native-public-transmit-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defund s14-fitted-literal-dispatch-pulse ()
 (let ((source (s14-public-parser-sources)))
   (with-fast-alist source (svex-rewrite-top (svex-subst (nth 4 *s14-dispatch-eqs*) source)))))
(make-event
 (b* ((physical (s14-public-tx-source-term t 0)) (source (s14-fitted-literal-dispatch-pulse))
    (p (s14-public-proof-for-difference (s14-public-bit-difference physical source) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-dispatch-strobe-agrees-with-the-original-connected-parser
   (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
     (equal (svex-eval (s14-public-tx-source-term t 0) env) (svex-eval (s14-fitted-literal-dispatch-pulse) env)))
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (s14-public-tx-source-term t 0))
     (rhs (s14-fitted-literal-dispatch-pulse)) (masks *s14-fitted-completion-inputs*) (proof ',p)))
     :in-theory (union-theories '((:e s14-public-tx-source-term) (:e s14-fitted-literal-dispatch-pulse)
       (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(defthmd s14-real-reply-pulse-is-the-original-parser-dispatch
 (implies (svex-env-boolmasks-ok env *s14-fitted-completion-inputs*)
  (equal (car (s14-public-low-response-values env))
         (svex-eval (nth 4 *s14-dispatch-eqs*) (svex-alist-eval (s14-public-parser-sources) env))))
 :hints (("Goal" :use (s14-dispatch-strobe-agrees-with-the-original-connected-parser
    (:instance s14-public-transmit-prior-ports-or-state (idx 0) (replyp t)))
   :in-theory (union-theories '(s14-fitted-literal-dispatch-pulse svex-rewrite-top-correct svex-eval-of-svex-subst
            s14-public-tx-source-series nth (:e zp) (:e natp)) (theory 'minimal-theory)) :do-not-induct t)))
