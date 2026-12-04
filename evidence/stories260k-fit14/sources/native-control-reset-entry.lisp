(in-package "SV")
(include-book "native-owner-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-owner-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-front-reset" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-native-legal-control-statep (prior)
  (and (s14-native-previous-controls-known prior)
       (s14-frontp (s14-native-front-view prior))
       (s14-mode-valid (s14-fitted-public-mode prior))))

(local
 (defthmd s14-known-native-prior-controls-include-the-winner-mask
   (implies (s14-native-previous-controls-known prior)
     (4vec-boolmaskp (svex-env-lookup (s14-public-register-key "winner") prior) 511))
   :hints (("Goal" :in-theory
      (union-theories '(s14-native-previous-controls-known
           svex-env-check-boolmasks (:e s14-public-register-key)
           (:e svar-p) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
      :do-not-induct t))))

(defthmd s14-native-legal-control-state-holds-after-the-compulsory-reset
  (implies (bitp rx)
    (s14-native-legal-control-statep (s14-reset-state-actual (s14-native-cold powerup) rx)))
  :hints (("Goal"
     :use (s14-first-qualified-reset-types-all-public-owner-control-bits
           (:instance s14-physical-owner-mode-is-empty-after-qualified-reset
                       (old (s14-native-cold powerup)))
           (:instance s14-native-serial-frontend-has-its-m1-reset-state
                       (old (s14-native-cold powerup))))
     :in-theory (union-theories '(s14-native-legal-control-statep
                        (:e s14-frontp) (:e s14-mode-valid))
                (theory 'minimal-theory))
     :do-not-induct t)))

(defthmd s14-native-legal-control-state-holds-after-each-later-reset
  (implies (and (bitp rx) (s14-native-legal-control-statep prior))
    (s14-native-legal-control-statep (s14-reset-state-actual prior rx)))
  :hints (("Goal"
     :use (s14-known-native-prior-controls-include-the-winner-mask
           s14-reset-establishes-all-owner-control-bits-with-a-known-old-winner
           (:instance s14-physical-owner-mode-is-empty-after-qualified-reset (old prior))
           (:instance s14-native-serial-frontend-has-its-m1-reset-state (old prior)))
     :in-theory (union-theories '(s14-native-legal-control-statep
                        (:e s14-frontp) (:e s14-mode-valid))
                (theory 'minimal-theory))
     :do-not-induct t)))
