; Derive the fitted cache port control masks from the existing public state invariant.
(in-package "SV")

(include-book "routed-command-masks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-cold-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-public-state-types-one-fitted-cache-write-port
   (implies (and (s14-native-legal-control-statep prior) (booleanp v) (bitp bank))
     (m5d-kv-port-typing v bank prior rx))
   :hints (("Goal"
     :cases ((equal v t) (equal bank 0))
     :use ((:instance m5ds-covered-native-mask-follows-from-the-old-service-state
             (need (m5d-kv-port-mask v bank :enable)))
           (:instance m5ds-covered-native-mask-follows-from-the-old-service-state
             (need (m5d-kv-port-mask v bank :location)))
           (:instance m5ds-covered-native-mask-follows-from-the-old-service-state
             (need (m5d-kv-port-mask v 0 :address))))
     :in-theory (union-theories '(m5d-kv-port-typing booleanp bitp
          (:e m5d-kv-port-mask) (:e m5ds-masks-covered) (:e svar-boolmasks-p) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-legal-public-state-types-every-fitted-cache-write-port
  (implies (s14-native-legal-control-statep prior)
    (m5d-rkv-all-write-ports-typed prior rx))
  :hints (("Goal"
    :use ((:instance s14-public-state-types-one-fitted-cache-write-port (v nil) (bank 0))
          (:instance s14-public-state-types-one-fitted-cache-write-port (v nil) (bank 1))
          (:instance s14-public-state-types-one-fitted-cache-write-port (v t) (bank 0))
          (:instance s14-public-state-types-one-fitted-cache-write-port (v t) (bank 1)))
    :in-theory (union-theories '(m5d-rkv-all-write-ports-typed (:e booleanp) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
