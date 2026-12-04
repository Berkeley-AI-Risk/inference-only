(in-package "SV")
(include-book "native-public-uart-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-reset-uart-pin-requires-no-boolean-mask
 (svex-env-boolmasks-ok env nil)
 :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
      :in-theory (enable svex-env-check-boolmasks) :do-not-induct t))))
(make-event
 (b* ((term (s14-public-uart-pin-form)) (zero (s14-uart-reset-expression term))
      (p (s14-public-proof-for-difference (s14-public-bit-difference zero 1) nil)))
  (value `(defthmd s14-native-uart-wire-idles-on-every-compulsory-reset
   (implies (bitp rx)
       (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior 0 rx)) 1))
   :hints (("Goal" :use ((:instance s14-physical-postedge-pin-from-real-clock (rst 0))
       (:instance s14-restricted-uart-registers-see-the-actual-reset-clock (term (s14-public-uart-pin-form)))
       (:instance s14-public-verified-outputs-agree
            (lhs (s14-uart-reset-expression (s14-public-uart-pin-form))) (rhs 1) (masks nil) (proof ',p)
            (env (s14-uart-inputs-below-reset rx prior))))
      :in-theory (union-theories '((:e bitp) (:e s14-public-uart-pin-form) (:e s14-uart-reset-expression)
       (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
       s14-reset-uart-pin-requires-no-boolean-mask svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
