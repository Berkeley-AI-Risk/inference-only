(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-fitted-clock-delay-depends-only-on-its-sampled-input
   (let ((term (svex-lookup (s14-public-register-key "core_clk")
                           (car (s14-machine-tables)))))
     (and term (equal (svex-vars term) '("core_clk"))
          (equal (svex-eval term '(("core_clk" . 0))) 0)))
   :hints (("Goal" :in-theory (union-theories '((:e s14-machine-tables)
        (:e s14-public-register-key) (:e svex-lookup) (:e svex-vars) (:e svex-eval)
        (:e car) (:e equal)) (theory 'minimal-theory))))))

(local
 (defthmd s14-clock-zero-input-evaluates-to-the-same-value-in-either-environment
   (svex-envs-agree '("core_clk") (cons '("core_clk" . 0) env) '(("core_clk" . 0)))
   :hints (("Goal" :in-theory (enable svex-envs-agree svex-env-lookup)))))

(defthmd s14-low-phase-sets-the-actual-exp-macro-clock-delay-to-zero
  (equal (svex-env-lookup (s14-public-register-key "core_clk")
                           (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil)))
         0)
  :hints (("Goal"
    :use (s14-fitted-clock-delay-depends-only-on-its-sampled-input
           (:instance s14-clock-zero-input-evaluates-to-the-same-value-in-either-environment
            (env (s14-public-native-base rst rx prior)))
           (:instance svex-eval-when-envs-agree
            (x (svex-lookup (s14-public-register-key "core_clk") (car (s14-machine-tables))))
            (env1 (cons '("core_clk" . 0) (s14-public-native-base rst rx prior)))
            (env2 '(("core_clk" . 0)))))
    :in-theory (union-theories '(s14-native-half-clock s14-public-native-base s14-public-base-env
                   svex-env-lookup-of-svex-alist-eval mv-nth (:e mv-nth) (:e zp)
                   car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
