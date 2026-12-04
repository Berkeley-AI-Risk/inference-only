(in-package "SV")
(include-book "native-cursor-control-join" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-winner-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-gated-winner-enable (guard ce)
  (svex-call '? (list guard ce 0)))

(local
 (defthmd s14-winner-test-is-selected-by-the-parked-cursor-guard
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (s14-gated-winner-enable guard ce) env)
            (svex-eval ce env)))
   :hints (("Goal" :in-theory (enable s14-gated-winner-enable
                                      svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))

(make-event
 (b* ((guard (s14-parked-cursor-guard))
      (ce (s14-public-pre-contact *s14-winner-clock-enable-name*))
      (term (s14-gated-winner-enable guard ce))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference term 0)
                         *s14-native-public-known-input-masks*)))
   (value
    `(defthmd s14-fitted-winner-ce-is-quiet-on-a-parked-cursor-clock
       (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                     (s14-parked-cursor-edge-p prior rst rx))
        (equal (svex-eval (s14-public-pre-contact *s14-winner-clock-enable-name*)
                          (s14-public-native-base rst rx prior)) 0))
       :hints (("Goal"
          :use (s14-native-legal-control-state-supplies-every-fitted-public-mask
                (:instance s14-winner-test-is-selected-by-the-parked-cursor-guard
                          (guard (s14-parked-cursor-guard))
                          (ce (s14-public-pre-contact *s14-winner-clock-enable-name*))
                          (env (s14-public-native-base rst rx prior)))
                (:instance s14-public-verified-outputs-agree
                          (lhs (s14-gated-winner-enable
                                 (s14-parked-cursor-guard)
                                 (s14-public-pre-contact *s14-winner-clock-enable-name*)))
                          (rhs 0) (masks *s14-native-public-known-input-masks*)
                          (proof ',proof) (env (s14-public-native-base rst rx prior))))
          :in-theory (union-theories '(s14-parked-cursor-edge-p
                   (:e s14-parked-cursor-guard) (:e s14-public-pre-contact) (:e s14-gated-winner-enable)
                   (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                   (:e svar-boolmasks-p) (:e svex-kind) (:e svex-quote->val)
                   svex-eval-of-quoted)
                 (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(local
 (defthmd s14-legal-native-state-has-the-old-winner-mask
   (implies (s14-native-legal-control-statep prior)
     (s14-native-winner-bits-known prior))
   :hints (("Goal" :in-theory (union-theories '(s14-native-legal-control-statep
                    s14-native-previous-controls-known s14-native-winner-bits-known
                    svex-env-check-boolmasks (:e svar-p) (:e s14-public-register-key)
                    (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-parked-physical-cursor-preserves-the-entire-public-control-invariant
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-parked-cursor-edge-p prior rst rx))
    (s14-native-legal-control-statep (s14-public-native-high prior rst rx)))
  :hints (("Goal" :use (s14-legal-native-state-has-the-old-winner-mask
                 s14-fitted-winner-ce-is-quiet-on-a-parked-cursor-clock
                 (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
                    (wire *s14-winner-clock-enable-name*))
                 s14-real-winner-disabled-ce-preserves-the-control-mask-without-any-public-state-premise
                 s14-native-public-control-stays-legal-on-a-parked-cursor-edge)
    :in-theory (union-theories '(s14-native-winner-bits-known s14-public-native-pre
          s14-native-observed-rise (:e svex-lookup) (:e s14-machine-tables)
          (:e mv-nth) (:e car) (:e cdr) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
