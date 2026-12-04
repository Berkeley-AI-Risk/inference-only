(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-exp-native-vcc-shadow-is-one-after-every-real-clock
 (implies (and (bitp rst) (bitp rx))
  (equal (svex-env-lookup (s14-public-register-key '("core" "exponential" . "VCC"))
                          (s14-public-native-high prior rst rx))
         1))
 :hints (("Goal"
   :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
                    (name '("core" "exponential" . "VCC"))))
   :in-theory (union-theories '((:e s14-public-register-form)
                            (:e s14-public-register-key)
                            (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
                (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
