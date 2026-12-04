(in-package "SV")
(include-book "native-exp-unrequested-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-actual-endpoint-request ()
  (svex-call 'bitand
    (list (s14-exp-disabled-test (s14-public-risen-term '(nil ("core" . "exp_valid") 1)) 1)
          (s14-exp-disabled-test (s14-public-risen-term '(nil ("core" . "endpoint_select_q") 1)) 1))))

(defund s14-exp-endpoint-guarded-disable (lane)
  (svex-call '? (list (s14-exp-actual-endpoint-request)
                      (s14-exp-disable-after-physical-setup lane) 1)))

(local
 (defthmd s14-exp-endpoint-disable-leaves-nonselected-data-four-valued
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(make-event
 (b* ((actual (s14-exp-endpoint-guarded-disable 0))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference actual 1) nil)))
   (value
     `(defthmd s14-every-fitted-exp-macro-is-disabled-on-an-endpoint-response
        (implies (and (natp lane) (< lane 8))
          (equal (svex-eval (s14-exp-endpoint-guarded-disable lane) env) 1))
        :hints (("Goal"
          :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
                  (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-exp-endpoint-guarded-disable 0)) (rhs 1)
                  (masks nil) (proof ',proof)))
          :in-theory (union-theories '(natp
                s14-exp-endpoint-disable-leaves-nonselected-data-four-valued
                (:e s14-exp-endpoint-guarded-disable) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
