; Carry the real fault latch with the joined service invariant. STEP uses
; the old proven zero instead of asking the input history for that bit.
(in-package "SV")

(include-book "native-joint-core-fault" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-service-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-exp-request" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fitted-full-cursor-mask-includes-the-non-exp-status
   (implies (s14-native-cursor-status-state-known prior)
     (s14-native-non-exp-cursor-status-state-known prior))
   :hints (("Goal"
     :use ((:instance svex-env-check-boolmasks-correct
                      (env prior) (boolmasks *s14-cursor-additional-status-masks*))
           (:instance s14-exp-covered-rows-pass-the-fitted-mask-checker
                      (needed *s14-non-exp-cursor-additional-status-masks*)
                      (supplied *s14-cursor-additional-status-masks*) (env prior)))
     :in-theory (union-theories '(s14-native-cursor-status-state-known
           s14-native-non-exp-cursor-status-state-known
           (:e svar-boolmasks-p) (:e s14-exp-mask-rows-covered-p))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defund s14-joined-clock-requires-data-except-the-established-launch-fault (pins rom prior ref)
  (if (equal (acl2::m5ds-phase pins ref) :launch)
    (let ((rst (car pins)) (rx (cadr pins)))
      (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
           (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks*
             (s14-public-native-high prior rst rx))))
    (s14-joined-service-clock-obligations-p pins rom prior ref)))

(defthmd s14-joined-clock-with-proved-old-fault-supplies-the-clock-obligations
  (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (equal (s14-core-delayed-fault prior) 0)
                (s14-joined-clock-requires-data-except-the-established-launch-fault pins rom prior ref))
    (s14-joined-service-clock-obligations-p pins rom prior ref))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :launch))
    :use (s14-fitted-full-cursor-mask-includes-the-non-exp-status
          s14-fitted-delayed-fault-is-cursor-field-one
          s14-from-alignment-each-actual-exp-request-belongs-to-the-original-age-one-lookup)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p
          s14-joined-clock-requires-data-except-the-established-launch-fault
          s14-joined-service-clock-obligations-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-joined-typed-clock-obligations-supply-the-core-fault-inputs
   (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                 (s14-joined-service-clock-obligations-p pins rom prior ref))
     (s14-core-fault-clock-inputs pins rom prior ref))
   :hints (("Goal"
     :use (s14-service-clock-obligations-supply-the-numerical-and-storage-inputs
           s14-fitted-full-cursor-mask-includes-the-non-exp-status)
     :in-theory (union-theories '(s14-joined-service-invariant-p s14-core-fault-clock-inputs
          s14-service-numerical-clock-inputs (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-joined-original-service-step-keeps-zero-physical-core-fault
  (implies (and (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
                (equal (s14-core-delayed-fault prior) 0)
                (s14-joined-clock-requires-data-except-the-established-launch-fault pins rom prior ref))
    (equal (s14-core-delayed-fault (s14-public-native-high prior (car pins) (cadr pins))) 0))
  :hints (("Goal"
    :use (s14-joined-clock-with-proved-old-fault-supplies-the-clock-obligations
          s14-joined-typed-clock-obligations-supply-the-core-fault-inputs
          s14-one-qualified-service-clock-preserves-zero-core-fault)
    :in-theory (union-theories '(s14-joined-service-invariant-p s14-joint-defined-scratch-p)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
