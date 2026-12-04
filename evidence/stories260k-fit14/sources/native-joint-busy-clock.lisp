(in-package "SV")
(include-book "native-busy-clock-readback" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-busy-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-observer-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-active-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-legal-released-clock-has-a-binary-successor-busy-bit
   (implies (and (bitp rx) (s14-native-legal-control-statep prior))
     (bitp (car (s14-fitted-public-mode (s14-public-native-high prior 1 rx)))))
   :hints (("Goal"
     :use ((:instance s14-actual-fitted-owner-mode-preserves-legality (rst 1))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask (rst 1)))
     :in-theory (union-theories '(s14-native-legal-control-statep s14-mode-valid (:e bitp)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-idle-joint-released-clock-starts-busy-exactly-on-the-original-launch
   (implies (and (equal (car pins) 1) (not (acl2::tp-get :plan ref))
                 (s14-joint-service-agrees rom prior phase ref)
                 (s14-joint-service-sample-ready pins rom prior ref))
     (equal (car (s14-fitted-public-mode (s14-public-native-high prior 1 (cadr pins))))
            (if (equal (acl2::m5ds-phase pins ref) :launch) 1 0)))
   :hints (("Goal"
     :use (s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
           s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
           s14-released-original-launch-is-exactly-the-observer-step
           (:instance s14-legal-released-clock-has-a-binary-successor-busy-bit (rx (cadr pins)))
           (:instance s14-effect-real-service-busy-rises-exactly-on-original-m1-step
             (s ref) (rx (cadr pins)))
           (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field
             (key :busy) (rx (cadr pins)))
           (:instance s14-released-post-busy-is-the-physical-successor-owner-field (rx (cadr pins)))
           (:instance s14-effect-actual-before-after-environments (rst 1) (rx (cadr pins)))
           (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
             (wire "chip/service/busy_Z") (name :busy)
             (snapshot (s14-public-native-post prior 1 (cadr pins))))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
             (rst 1) (rx (cadr pins))))
     :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
          s14-fitted-old-busy-and-length-match s14-native-legal-control-statep bitp
          (:e s14-effect-coordinate-index) (:e strip-cars) (:e member-equal)
          (:e s14-snapshot-classify-strobes) (:e assoc-equal) (:e stringp)
          nth (:e nth) (:e zp) (:e binary-+)
          (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-asserted-reset-original-next-is-the-reset-state
   (implies (equal (car pins) 0)
     (equal (acl2::m5ds-next pins edge rom ref) (acl2::tp-reset)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-next acl2::tp-cycle mv-nth (:e mv-nth)
                         (:e zp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-clock-preserves-the-physical-busy-owner-alignment
  (let ((next (s14-public-native-high prior (car pins) (cadr pins)))
        (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref))
      (equal (car (s14-fitted-public-mode next))
             (if (acl2::tp-get :plan next-ref) 1 0))))
  :hints (("Goal"
    :cases ((equal (car pins) 0)
            (acl2::tp-get :plan ref)
            (equal (acl2::m5ds-phase pins ref) :clear))
    :use (s14-idle-joint-released-clock-starts-busy-exactly-on-the-original-launch
          s14-original-released-owner-changes-exactly-on-launch-clear-or-done
          s14-asserted-reset-original-next-is-the-reset-state
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          s14-joint-noncancelled-command-samples-the-literal-source-done
          (:instance acl2::m5ds-phase-launch-or-append-is-idle (acl2::pins pins) (acl2::s ref))
          (:instance s14-physical-reset-establishes-the-original-busy-and-tape-length (rx (cadr pins)))
          (:instance s14-released-owned-busy-stays-set-exactly-without-clear-and-done (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-service-agrees s14-routed-uart-agrees
          s14-joint-service-sample-ready m5ds-cursor-cache-and-tape s14-fitted-old-busy-and-length-match
          acl2::m5ds-phase member-eq member-equal bitp (:e bitp) (:e equal)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
