(in-package "SV")
(include-book "native-public-transmit-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-register-view-lookup-in-fitted-env-prefix
 (equal (svex-env-lookup key (cons (cons name word) env))
        (if (and (svar-p name) (equal (svar-fix key) name)) (4vec-fix word) (svex-env-lookup key env)))
 :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))
(defun s14-public-transmit-prior-subst ()
 (append (s14-public-terms-of-fields *s14-public-serializer-state* :old)
         (s14-public-terms-of-fields *s14-public-tx-state* :old)))
(local (defthmd s14-transmit-state-vars-see-only-the-real-prior-registers
 (svex-envs-agree (svex-alist-vars (s14-public-transmit-prior-subst))
                  (s14-public-native-base rst rx prior) prior)
 :hints (("Goal" :in-theory (union-theories '(svex-envs-agree s14-public-native-base s14-public-base-env
                    s14-register-view-lookup-in-fitted-env-prefix svex-env-lookup-of-append
                    (:e svar-fix) (:e svar-p) (:e equal) (:e svex-alist-vars) (:e s14-public-transmit-prior-subst)
                    (:e s14-machine-tables) (:e svex-env-boundp) (:e car) (:e cdr) (:e endp)
                    car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-transmit-fields-see-only-the-prior
 (and (equal (svex-alist-eval (s14-public-terms-of-fields *s14-public-serializer-state* :old) (s14-public-native-base rst rx prior))
             (svex-alist-eval (s14-public-terms-of-fields *s14-public-serializer-state* :old) prior))
      (equal (svex-alist-eval (s14-public-terms-of-fields *s14-public-tx-state* :old) (s14-public-native-base rst rx prior))
             (svex-alist-eval (s14-public-terms-of-fields *s14-public-tx-state* :old) prior)))
 :hints (("Goal" :use (s14-transmit-state-vars-see-only-the-real-prior-registers
   (:instance svex-alist-eval-when-envs-agree (x (s14-public-terms-of-fields *s14-public-serializer-state* :old))
                (env1 (s14-public-native-base rst rx prior)) (env2 prior))
   (:instance svex-alist-eval-when-envs-agree (x (s14-public-terms-of-fields *s14-public-tx-state* :old))
                (env1 (s14-public-native-base rst rx prior)) (env2 prior)))
  :in-theory (union-theories '(svex-envs-agree (:e s14-public-terms-of-fields) (:e svex-alist-vars)
               (:e s14-public-transmit-prior-subst) (:e car) (:e cdr) (:e endp) car-cons cdr-cons)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-transmitter-view-depends-only-on-prior-native-registers
 (equal (s14-fitted-transmitter-view (s14-public-native-base rst rx prior)) (s14-fitted-transmitter-view prior))
 :hints (("Goal" :use (s14-transmit-fields-see-only-the-prior)
   :in-theory (union-theories '(s14-fitted-transmitter-view s14-public-state-view) (theory 'minimal-theory)))))
