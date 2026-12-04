; Parked original service clocks derive the successor core-control masks from
; the physical parked transition. A STEP still needs the old fault bit clear.
(in-package "SV")

(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-parked-branch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-service-owner-exclusive" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-joint-effect-parked" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-legal-public-state-supplies-each-core-control-mask
  (implies (s14-native-legal-control-statep registers)
    (s14-core-control-words-known registers))
  :hints (("Goal"
    :in-theory (union-theories '(s14-native-legal-control-statep s14-native-previous-controls-known
         s14-core-control-words-known svex-env-check-boolmasks (:e s14-public-register-key)
         (:e svar-p) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-exclusive-original-owner-means-nonrun-is-clear-or-idle
   (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                 (equal (car pins) 1)
                 (not (equal (acl2::m5ds-phase pins ref) :run)))
     (or (equal (acl2::m5ds-phase pins ref) :clear) (not (acl2::tp-get :plan ref))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(acl2::m5ds-phase (:e equal)) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-released-clear-phase-means-the-old-frame-is-an-accepted-clear
   (implies (equal (acl2::m5ds-phase pins ref) :clear)
     (and (not (acl2::tp-get :tx ref)) (s14-effect-m1-clear-p (s14-m1-received-frame ref))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
          s14-effect-m1-clear-p mv-nth (:e mv-nth) (:e equal)
          (:e car) (:e cdr) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-clear-phase-lowers-the-fitted-permit-without-numerical-readiness
   (let ((rx (cadr pins)))
     (implies (and (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :clear))
       (equal (s14-public-real-permit prior 1 rx) 0)))
   :hints (("Goal"
     :use (s14-released-clear-phase-means-the-old-frame-is-an-accepted-clear
           s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
           (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy
             (s ref) (rx (cadr pins)))
           (:instance s14-effect-actual-released-contacts-follow-fitted-reply-classification
             (rx (cadr pins)))
           (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append
             (rst 1) (rx (cadr pins)))
           (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
             (rst 1) (rx (cadr pins))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          s14-native-legal-control-statep s14-public-real-permit
          (:e s14-effect-m1-clear-p) (:e acl2::tp-kind) (:e acl2::tp-token)
          (:e car) (:e cdr) (:e equal) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (bitp rst) (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (s14-parked-cursor-edge-p prior rst rx)))
  :hints (("Goal"
    :use (s14-exclusive-original-owner-means-nonrun-is-clear-or-idle
          s14-aligned-clear-phase-lowers-the-fitted-permit-without-numerical-readiness
          s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
          (:instance s14-the-physical-cursor-is-parked-exactly-on-reset-clear-or-idle
            (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-fitted-old-busy-and-length-match (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-parking-qualifies-the-numerical-service-clock-except-the-old-fault-on-launch
  (let ((rst (car pins)) (rx (cadr pins)))
    (implies (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (equal (acl2::m5ds-phase pins ref) :run))
                  (implies (equal (acl2::m5ds-phase pins ref) :launch)
                    (equal (nth 1 (m5d-vg-cursor-view prior)) 0)))
      (s14-service-numerical-clock-inputs pins rom prior ref)))
  :hints (("Goal"
    :use (s14-aligned-nonrunning-original-service-picks-the-physical-parked-transition
          (:instance s14-the-parked-physical-cursor-preserves-the-entire-public-control-invariant
            (rst (car pins)) (rx (cadr pins)))
          (:instance s14-legal-public-state-supplies-each-core-control-mask
            (registers (s14-public-native-high prior (car pins) (cadr pins)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-service-numerical-clock-inputs m5ds-terminal-winner-input m5ds-source-commit
          car-cons cdr-cons (:e member-equal) (:e equal) (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
