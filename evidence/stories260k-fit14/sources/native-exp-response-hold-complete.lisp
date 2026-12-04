(in-package "SV")
(include-book "native-exp-unrequested-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(include-book "native-exp-endpoint-disable" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))

(defund s14-physical-exp-response-valid-word (high)
  (4vec-concat 1
    (svex-env-lookup (s14-public-register-key '("core" . "exp_valid")) high) 0))

(local
 (defthmd s14-exp-valid-one-bit-term-is-its-four-valued-projection
   (equal (svex-eval (s14-public-limit-term 1 rhs) env)
          (4vec-concat 1 (svex-eval rhs env) 0))
   :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval-of-svex-call
                                    svexlist-eval svex-apply)
                                  (4vec-concat))))))

(local
 (defthmd s14-exp-physical-zero-test-is-exact
   (equal (svex-eval (s14-exp-disabled-test term 0) env)
          (if (equal (svex-eval term env) 0) 1 0))
   :hints (("Goal"
     :in-theory (enable s14-exp-disabled-test s14-public-limit-term svex-eval
                   svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-no-request-test-reads-the-real-following-valid-bit
   (implies (and (bitp rst) (bitp rx))
     (equal (svex-eval (s14-exp-actual-no-request) (s14-public-native-base rst rx prior))
            (if (equal (s14-physical-exp-response-valid-word (s14-public-native-high prior rst rx)) 0)
                1 0)))
   :hints (("Goal"
     :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
                (name '("core" . "exp_valid"))))
     :in-theory (union-theories '(s14-exp-actual-no-request s14-exp-physical-zero-test-is-exact
                     s14-public-risen-term s14-physical-exp-response-valid-word
                     s14-exp-valid-one-bit-term-is-its-four-valued-projection
                     car-cons cdr-cons)
             (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-disable-test-observes-the-real-setup-half-clock
   (implies (and (bitp rst) (bitp rx))
     (equal (svex-eval (s14-exp-disable-after-physical-setup lane)
                       (s14-public-native-base rst rx prior))
            (svex-eval (s14-exp-latch-disable-guard lane)
                       (s14-exp-disabled-rise-lookup prior rst rx))))
   :hints (("Goal"
     :use ((:instance s14-public-rising-form-meaning
              (rhs (s14-exp-latch-disable-guard lane))
              (seq (car (s14-machine-tables)))
              (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-exp-disable-after-physical-setup
             s14-exp-disabled-rise-lookup s14-public-native-base s14-native-half-clock
             s14-public-base-env
             s14-public-static-params-are-an-env mv-nth (:e mv-nth) (:e zp)
             car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-unrequested-exp-clock-keeps-every-prior-latch-word
  (let ((next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (natp lane) (< lane 8)
                  (equal (s14-physical-exp-response-valid-word next) 0))
      (equal (s14-exp-latch-word lane next)
             (s14-exp-latch-word lane prior))))
  :hints (("Goal"
     :use (s14-exp-no-request-test-reads-the-real-following-valid-bit
           s14-exp-disable-test-observes-the-real-setup-half-clock
           s14-exp-disabled-physical-clock-keeps-the-entire-prior-lane-word
           (:instance s14-no-physical-exp-response-disables-every-fitted-rom-latch
               (env (s14-public-native-base rst rx prior))))
     :in-theory (theory 'minimal-theory)
     :do-not '(preprocess) :do-not-induct t)))

(defund s14-physical-exp-endpoint-word (high)
  (4vec-concat 1
    (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) high) 0))

(local
 (defthmd s14-exp-physical-one-test-is-exact
   (equal (svex-eval (s14-exp-disabled-test term 1) env)
          (if (equal (svex-eval term env) 1) 1 0))
   :hints (("Goal"
     :in-theory (enable s14-exp-disabled-test s14-public-limit-term svex-eval
                   svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-eval-bitand-when-both-inputs-are-one
   (implies (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1))
     (equal (svex-eval (svex-call 'bitand (list a b)) env) 1))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand)))))

(local
 (defthmd s14-exp-next-valid-and-endpoint-qualify-the-latch-disable
   (let ((next (s14-public-native-high prior rst rx)))
     (implies (and (bitp rst) (bitp rx)
                   (equal (s14-physical-exp-response-valid-word next) 1)
                   (equal (s14-physical-exp-endpoint-word next) 1))
       (equal (svex-eval (s14-exp-actual-endpoint-request)
                         (s14-public-native-base rst rx prior)) 1)))
   :hints (("Goal"
     :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
              (name '("core" . "exp_valid")))
           (:instance s14-public-fitted-register-on-the-real-rising-edge
              (name '("core" . "endpoint_select_q"))))
     :in-theory (union-theories '(s14-exp-actual-endpoint-request
           s14-exp-eval-bitand-when-both-inputs-are-one s14-exp-physical-one-test-is-exact
           s14-public-risen-term s14-exp-valid-one-bit-term-is-its-four-valued-projection
           s14-physical-exp-response-valid-word s14-physical-exp-endpoint-word car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-eval-true-enable-guard-selects-the-latch-test
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (svex-call '? (list guard active inactive)) env)
            (svex-eval active env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-? 3vec-?)))))

(defthmd s14-real-exp-endpoint-response-keeps-every-prior-latch-word
  (let ((next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (natp lane) (< lane 8)
                  (equal (s14-physical-exp-response-valid-word next) 1)
                  (equal (s14-physical-exp-endpoint-word next) 1))
      (equal (s14-exp-latch-word lane next)
             (s14-exp-latch-word lane prior))))
  :hints (("Goal"
     :use (s14-exp-next-valid-and-endpoint-qualify-the-latch-disable
           s14-exp-disable-test-observes-the-real-setup-half-clock
           s14-exp-disabled-physical-clock-keeps-the-entire-prior-lane-word
           (:instance s14-every-fitted-exp-macro-is-disabled-on-an-endpoint-response
               (env (s14-public-native-base rst rx prior)))
           (:instance s14-exp-eval-true-enable-guard-selects-the-latch-test
              (guard (s14-exp-actual-endpoint-request))
              (active (s14-exp-disable-after-physical-setup lane))
              (inactive 1) (env (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-exp-endpoint-guarded-disable) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defund s14-exp-fitted-asserted-reset-test ()
  (s14-exp-disabled-test (s14-public-limit-term 1 (svex-var "service_rst_n")) 0))

(defund s14-exp-guarded-reset-valid ()
  (svex-call '? (list (s14-exp-fitted-asserted-reset-test)
                      (s14-public-risen-term '(nil ("core" . "exp_valid") 1)) 0)))

(local
 (defthmd s14-exp-reset-proof-permits-arbitrary-four-valued-prior
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(make-event
 (b* ((actual (s14-exp-guarded-reset-valid))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference actual 0) nil)))
   (value
     `(defthmd s14-guarded-physical-exp-valid-is-zero-on-an-asserted-reset
        (equal (svex-eval (s14-exp-guarded-reset-valid) env) 0)
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-exp-guarded-reset-valid)) (rhs 0)
                  (masks nil) (proof ',proof)))
          :in-theory (union-theories '(s14-exp-reset-proof-permits-arbitrary-four-valued-prior
                (:e s14-exp-guarded-reset-valid) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(local
 (defthmd s14-exp-actual-zero-reset-activates-its-reset-guard
   (equal (svex-eval (s14-exp-fitted-asserted-reset-test)
                     (s14-public-native-base 0 rx prior)) 1)
   :hints (("Goal"
     :in-theory (e/d (s14-exp-fitted-asserted-reset-test s14-exp-physical-zero-test-is-exact
                      s14-public-limit-term s14-public-native-base s14-public-base-env
                      svex-env-lookup svex-env-fastlookup svex-eval svexlist-eval svex-apply)
                     (s14-machine-tables (:e s14-machine-tables)))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-asserted-physical-reset-leaves-exp-no-request-from-any-prior-state
  (implies (bitp rx)
    (equal (s14-physical-exp-response-valid-word (s14-public-native-high prior 0 rx)) 0))
  :hints (("Goal"
    :use (s14-exp-actual-zero-reset-activates-its-reset-guard
          (:instance s14-guarded-physical-exp-valid-is-zero-on-an-asserted-reset
             (env (s14-public-native-base 0 rx prior)))
          (:instance s14-exp-eval-true-enable-guard-selects-the-latch-test
             (guard (s14-exp-fitted-asserted-reset-test)) (inactive 0)
             (active (s14-public-risen-term '(nil ("core" . "exp_valid") 1)))
             (env (s14-public-native-base 0 rx prior)))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
             (name '("core" . "exp_valid")) (rst 0)))
    :in-theory (union-theories '(s14-exp-guarded-reset-valid s14-public-risen-term
             s14-physical-exp-response-valid-word s14-exp-valid-one-bit-term-is-its-four-valued-projection
             (:e bitp) car-cons cdr-cons)
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-exp-physical-reset-preserves-the-latch-word-for-any-prior-state
  (implies (and (bitp rx) (natp lane) (< lane 8))
     (equal (s14-exp-latch-word lane (s14-public-native-high prior 0 rx))
            (s14-exp-latch-word lane prior)))
  :hints (("Goal"
     :use (s14-asserted-physical-reset-leaves-exp-no-request-from-any-prior-state
           (:instance s14-real-unrequested-exp-clock-keeps-every-prior-latch-word (rst 0)))
     :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
