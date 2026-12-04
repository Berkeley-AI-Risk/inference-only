; Preserve the original value of each initialized fitted scalar cell on the
; actual service clock. Only the selected scalar store needs its result.
(in-package "SV")

(include-book "native-scalar-m1-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-source-cold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-serial-preparation-preserves-the-scalar-storage-witness
   (let ((prepared (acl2::m5ds-serial-prepared rx ref)))
     (and (equal (acl2::tp-get :ram prepared) (acl2::tp-get :ram ref))
          (equal (acl2::s14-cold-latched-destination prepared)
                 (acl2::s14-cold-latched-destination ref))
          (equal (s14-scalar-qualified-original-clock bank prior rx rom prepared)
                 (s14-scalar-qualified-original-clock bank prior rx rom ref))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scalar-qualified-original-clock
            s14-scratch-original-txn s14-scratch-original-write-clock
            acl2::s14-cold-latched-destination acl2::s14-cold-decoded-destination
            acl2::s14-cold-current-decode acl2::m5ds-serial-preparation-preserves-original-engine-registers
            (:e member-equal) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-unmarked-scalars-have-no-cold-frame-obligation
   (s14-native-defined-scalar-agrees bank nil prior ram rom tape)
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-defined-scalar-agrees
           acl2::s14-word-defined acl2::tp-get assoc-equal bitops::logbitp-n-0
           (:e endp) (:e cdr) (:e nfix) (:e equal) (:e member-equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-running-service-scalar-store-updates-the-original-initialized-value
  (let* ((rx (cadr pins))
         (next (acl2::m5ds-next pins edge rom ref))
         (next-marks (s14-original-service-cold-marks-next pins rom ref marks))
         (next-physical (s14-public-native-high prior (car pins) rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                  (s14-original-service-cold-state-p ref marks)
                  (s14-native-defined-scalar-agrees bank marks prior
                    (acl2::tp-get :ram ref) rom tape)
                  (implies (equal (acl2::m5ds-phase pins ref) :run)
                    (s14-scalar-qualified-original-clock bank prior rx rom ref)))
      (s14-native-defined-scalar-agrees bank next-marks next-physical
        (acl2::tp-get :ram next) rom tape)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance s14-serial-preparation-preserves-the-scalar-storage-witness (rx (cadr pins)))
          (:instance s14-one-original-engine-clock-preserves-every-defined-fitted-scalar
            (physical prior) (rx (cadr pins)) (ref (acl2::m5ds-serial-prepared (cadr pins) ref)))
          (:instance s14-unmarked-scalars-have-no-cold-frame-obligation
            (prior (s14-public-native-high prior (car pins) (cadr pins)))
            (ram (acl2::tp-get :ram (acl2::m5ds-next pins edge rom ref)))))
    :in-theory (union-theories '(s14-original-service-cold-state-p s14-original-service-cold-marks-next
          (:e member-equal) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
