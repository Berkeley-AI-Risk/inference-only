(in-package "SV")
(include-book "native-exp-rom-full-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-disable-after-physical-setup (lane)
  (s14-public-rising-form (s14-exp-latch-disable-guard lane)
                         (car (s14-machine-tables)) (cadddr (s14-machine-tables))))

(defund s14-exp-actual-no-request ()
  (s14-exp-disabled-test (s14-public-risen-term '(nil ("core" . "exp_valid") 1)) 0))

(defun s14-exp-disabled-unless-actual-request (lane)
  (svex-call '? (list (s14-exp-actual-no-request)
                       (s14-exp-disable-after-physical-setup lane) 1)))

(local
 (defthmd s14-exp-all-disabled-tests-have-the-same-fitted-setup-expression
   (implies (and (natp lane) (< lane 8))
      (equal (s14-exp-disable-after-physical-setup lane)
             (s14-exp-disable-after-physical-setup 0)))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories '(natp (:e s14-exp-disable-after-physical-setup))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-nil-typed-exp-environment-admits-all-previous-values
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local
 (defthmd s14-exp-eval-true-svex-guard-selects-the-live-word
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (svex-call '? (list guard active inactive)) env)
            (svex-eval active env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-? 3vec-?)))))

(local
 (defthmd s14-exp-actual-no-request-selects-the-disable-obligation
   (implies (equal (svex-eval (s14-exp-actual-no-request) env) 1)
     (equal (svex-eval (s14-exp-disabled-unless-actual-request lane) env)
            (svex-eval (s14-exp-disable-after-physical-setup lane) env)))
   :hints (("Goal"
     :use ((:instance s14-exp-eval-true-svex-guard-selects-the-live-word
              (guard (s14-exp-actual-no-request))
              (active (s14-exp-disable-after-physical-setup lane))
              (inactive 1)))
     :in-theory (union-theories '(s14-exp-disabled-unless-actual-request)
                                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(make-event
 (b* ((actual (s14-exp-disabled-unless-actual-request 0))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference actual 1) nil)))
   (value
     `(defthmd s14-no-physical-exp-response-disables-every-fitted-rom-latch
        (implies (and (natp lane) (< lane 8)
                      (equal (svex-eval (s14-exp-actual-no-request) env) 1))
            (equal (svex-eval (s14-exp-disable-after-physical-setup lane) env) 1))
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                         (lhs (s14-exp-disabled-unless-actual-request 0)) (rhs 1)
                         (masks nil) (proof ',proof))
                (:instance s14-exp-actual-no-request-selects-the-disable-obligation (lane 0))
                s14-exp-all-disabled-tests-have-the-same-fitted-setup-expression)
          :in-theory (union-theories '(s14-nil-typed-exp-environment-admits-all-previous-values
                (:e s14-exp-disabled-unless-actual-request) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
