(in-package "SV")
(include-book "native-control-reset-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-boolmask-lookup-through-append
   (equal (svar-boolmasks-lookup var (append front back))
          (if (hons-get (svar-fix var) front)
              (svar-boolmasks-lookup var front)
            (svar-boolmasks-lookup var back)))
   :hints (("Goal" :in-theory (enable svar-boolmasks-lookup hons-get)
            :do-not-induct t))))

(defthmd s14-known-bits-cover-the-combined-mask-list
   (implies (and (svex-env-boolmasks-ok env front)
                 (svex-env-boolmasks-ok env back))
     (svex-env-boolmasks-ok env (append front back)))
   :hints (("Goal"
     :use ((:instance svex-env-boolmasks-ok-necc
             (boolmasks front) (v (svex-env-boolmasks-ok-witness env (append front back))))
           (:instance svex-env-boolmasks-ok-necc
             (boolmasks back) (v (svex-env-boolmasks-ok-witness env (append front back)))))
     :expand ((svex-env-boolmasks-ok env (append front back)))
     :in-theory (union-theories '(s14-boolmask-lookup-through-append) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-native-legal-control-state-supplies-every-fitted-public-mask
   (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
     (svex-env-boolmasks-ok (s14-public-native-base rst rx prior)
                            *s14-native-public-known-input-masks*))
   :hints (("Goal"
     :use (s14-typed-native-control-registers-supply-every-owner-input-mask
           s14-fitted-receiver-view-justifies-field-masks
           (:instance s14-known-bits-cover-the-combined-mask-list
              (env (s14-public-native-base rst rx prior))
              (front *s14-fitted-completion-inputs*) (back *s14-receiver-state-masks*)))
     :in-theory (union-theories '(s14-native-legal-control-statep s14-fitted-owner-inputs-known
               s14-frontp s14-native-front-view s14-fitted-receiver-known
               car-cons cdr-cons (:e binary-append)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
