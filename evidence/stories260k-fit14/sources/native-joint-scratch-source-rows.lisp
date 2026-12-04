; Match the cold source write marks to the set of defined fitted scratch rows.
(in-package "SV")

(include-book "native-joint-source-cold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-word-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-no-original-write-marks-need-no-defined-scratch-rows
   (s14-scratch-marker-implies-row-defined bank probe nil defined)
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-marker-implies-row-defined acl2::s14-word-defined
                  acl2::tp-get assoc-equal bitops::logbitp-n-0 (:e consp) (:e nfix)
                  (:e car) (:e cdr) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-serial-preparation-preserves-the-source-latched-scratch-destination
   (equal (acl2::s14-cold-latched-destination (acl2::m5ds-serial-prepared rx ref))
          (acl2::s14-cold-latched-destination ref))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::s14-cold-latched-destination
         acl2::s14-cold-decoded-destination acl2::s14-cold-current-decode
         acl2::m5ds-serial-preparation-preserves-original-engine-registers
         (:e member-equal) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-original-service-marks-and-defined-ordinary-rows-advance-together
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe)
                (s14-original-service-cold-state-p ref marks)
                (s14-scratch-marker-implies-row-defined bank probe marks defined))
    (s14-scratch-marker-implies-row-defined bank probe
      (s14-original-service-cold-marks-next pins rom ref marks)
      (s14-scratch-service-defined-next bank pins rom ref defined)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-serial-preparation-preserves-the-source-latched-scratch-destination
             (rx (cadr pins)))
          (:instance s14-cold-marks-and-native-initialized-rows-advance-together
             (s (acl2::m5ds-serial-prepared (cadr pins) ref)))
          (:instance s14-no-original-write-marks-need-no-defined-scratch-rows (defined nil)))
    :in-theory (union-theories '(s14-original-service-cold-state-p
         s14-original-service-cold-marks-next s14-scratch-service-defined-next (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
