; A reset, command, or idle edge has no selected engine data inputs.
(in-package "SV")

(include-book "native-joint-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-nonrunning-released-clock-has-a-typed-permit-and-a-parked-cursor
   (b* ((pins (list 1 rx)))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (acl2::m5ds-exclusive-reference-owner-p ref)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (equal (s14-core-delayed-fault prior) 0)
                   (not (equal (acl2::m5ds-phase pins ref) :run)))
       (and (bitp (s14-public-real-permit prior 1 rx))
            (s14-parked-cursor-edge-p prior 1 rx))))
   :hints (("Goal"
     :use ((:instance s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
              (pins (list 1 rx)))
           (:instance s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
              (pins (list 1 rx)))
           (:instance s14-joint-released-command-observes-reset-and-the-original-clear-permit
              (pins (list 1 rx)))
           (:instance s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
              (pins (list 1 rx)))
           s14-fitted-delayed-fault-is-cursor-field-one)
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-public-real-permit
           (:e bitp) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-legal-nonrunning-pins-supply-the-selected-arithmetic-premises
  (b* ((rst (car pins)) (rx (cadr pins)))
    (implies (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (equal (s14-core-delayed-fault prior) 0)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (and (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
           (s14-joined-selected-divider-intake-p pins rom prior ref past intake))))
  :hints (("Goal"
    :cases ((equal (car pins) 1))
    :use ((:instance s14-nonrunning-released-clock-has-a-typed-permit-and-a-parked-cursor
             (rx (cadr pins)))
          (:instance s14-the-physical-cursor-is-parked-exactly-on-reset-clear-or-idle
             (rst 1) (rx (cadr pins)))
          (:instance s14-real-divider-load-on-binary-permit-requires-released-service
             (rst 1) (rx (cadr pins)))
          (:instance s14-a-live-divider-request-is-at-the-original-age-two-cursor
             (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-joined-arithmetic-selected-data-p s14-joined-exp-selected-fetch-p
          s14-joined-selected-divider-intake-p (:e bitp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
