(in-package "SV")
(include-book "native-exp-request-route" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-response-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defthmd s14-the-exp-capture-equation-is-the-actual-two-half-clock-capture-condition
  (implies (and (bitp rst) (bitp rx))
    (equal (svex-eval (s14-exp-fitted-input-capture-term lane)
                      (s14-public-native-base rst rx prior))
           (svex-eval (s14-exp-native-lane-transfer-enabled lane)
                      (s14-exp-native-rise-expression-env prior rst rx))))
  :hints (("Goal"
    :use ((:instance s14-public-rising-form-meaning
                        (rhs (s14-exp-native-lane-transfer-enabled lane))
                        (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables)))))
    :in-theory (union-theories '(s14-exp-fitted-input-capture-term s14-exp-native-rise-expression-env
               s14-native-half-clock s14-public-native-base s14-public-base-env s14-public-static-params-are-an-env
               acl2::mv-nth (:e acl2::mv-nth) (:e zp) car-cons cdr-cons)
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-exp-lookup-address-is-the-address-on-the-real-low-half-clock
  (equal (svex-eval (s14-exp-fitted-address-on-the-physical-setup-half-clock)
                    (s14-public-native-base rst rx prior))
         (s14-exp-native-sampled-address prior rst rx))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-fitted-address-on-the-physical-setup-half-clock
              s14-exp-native-sampled-address s14-native-exp-low-parameter-environment
              svex-eval-of-svex-compose svex-alist-eval svex-eval-of-quoted
              (:e svex-kind) (:e svex-quote->val) (:e svar-fix) (:e svar-p)
              (:e car) (:e cdr) (:e consp) car-cons cdr-cons append)
            (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
