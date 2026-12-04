(in-package "SV")
(include-book "native-uart-physical-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (defthmd s14-physical-metadata-done-reads-the-actual-finish-driver
   (equal (svex-env-lookup "done" (s14-fitted-metadata-env base))
          (svex-eval (s14-uart-native-finish-driver) base))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
            (:e s14-physical-reply-metadata-sources) (:e s14-uart-native-finish-driver)
            (:e svex-lookup))
          (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-completion-terms-do-not-require-typed-old-data
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(make-event
 (b* ((left (m5d-kv-specialize (s14-uart-native-finish-driver)))
      (right (m5d-kv-pre-pin "chip/service/done_Z"))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference left right) nil)))
   (value
     `(defthmd s14-specialized-routed-done-and-uart-finish-are-one-fitted-bit
        (equal (svex-eval (m5d-kv-specialize (s14-uart-native-finish-driver)) env)
               (svex-eval (m5d-kv-pre-pin "chip/service/done_Z") env))
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs (m5d-kv-specialize (s14-uart-native-finish-driver)))
                  (rhs (m5d-kv-pre-pin "chip/service/done_Z"))
                  (masks nil) (proof ',proof)))
          :in-theory (union-theories '(s14-aligned-completion-terms-do-not-require-typed-old-data
                (:e s14-uart-native-finish-driver) (:e m5d-kv-specialize) (:e m5d-kv-pre-pin)
                (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(defthmd s14-actual-uart-completion-is-the-routed-tape-done-contact
  (equal (svex-env-lookup "done" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))
         (m5d-kv-probe-bit "chip/service/done_Z" prior rx))
  :hints (("Goal"
    :use ((:instance s14-physical-metadata-done-reads-the-actual-finish-driver
             (base (s14-public-native-base 1 rx prior)))
          (:instance s14-specialized-routed-done-and-uart-finish-are-one-fitted-bit
             (env (s14-public-native-base 1 rx prior)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-uart-native-finish-driver))))
    :in-theory (union-theories '(m5d-kv-probe-bit) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
