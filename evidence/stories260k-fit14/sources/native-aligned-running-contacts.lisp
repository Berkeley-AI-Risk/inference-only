; The current public alignment gives the running clock's released contacts
; before checking any numerical or storage condition for that clock.
(in-package "SV")

(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slot-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-original-running-clock-has-released-physical-permit
  (let* ((rx (cadr pins)) (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (svex-env-lookup "chip/service/n216_7" pre) 1)
           (equal (s14-control-sample :permit pre) 1)
           (equal (s14-control-sample :rst pre) 1))))
  :hints (("Goal"
    :use (s14-original-run-has-no-accepted-clear
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy
            (s ref) (rx (cadr pins)))
          (:instance s14-effect-actual-released-contacts-follow-fitted-reply-classification
            (rx (cadr pins)))
          (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append
            (rst 1) (rx (cadr pins)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins)))
          (:instance s14-effect-actual-before-after-environments (rst 1) (rx (cadr pins)))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
            (wire "chip/service/n216_7") (name :permit)
            (snapshot (s14-public-native-pre prior 1 (cadr pins))))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
            (wire "chip/service/service_rst_n") (name :rst)
            (snapshot (s14-public-native-pre prior 1 (cadr pins)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
         s14-native-legal-control-statep (:e assoc-equal) (:e stringp)
         (:e s14-effect-m1-clear-p) (:e acl2::tp-kind) (:e acl2::tp-token)
         (:e car) (:e cdr) (:e equal) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-nonterminal-running-clock-has-the-physical-store-controls
  (let* ((rx (cadr pins)) (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))))
      (and (equal (svex-env-lookup "chip/service/n216_7" pre) 1)
           (equal (svex-env-lookup "chip/service/done_Z" pre) 0))))
  :hints (("Goal"
    :use (s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-event-observer-sees-no-early-completion-away-from-the-last-instruction-and-lane
                      (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
