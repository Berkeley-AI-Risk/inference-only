(in-package "SV")
(include-book "native-joint-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-parked" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
  (implies (and (s14-routed-uart-agrees prior phase ref)
                (s14-fitted-old-busy-and-length-match prior ref))
    (s14-effect-old-service-fields-agree prior ref))
  :hints (("Goal"
    :use (s14-old-uart-and-physical-busy-and-length-determine-the-service-owner)
    :in-theory (union-theories '(s14-effect-old-service-fields-agree m5ds-old-public-owner-agreement)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-released-original-nonrunning-sample-has-the-parked-effect-domain
   (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                 (not (equal (acl2::m5ds-phase (list 1 rx) ref) :run)))
     (s14-effect-m1-parked-domain ref))
   :hints (("Goal"
     :cases ((acl2::tp-get :plan ref) (acl2::tp-get :tx ref))
     :use ((:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
     :in-theory (union-theories '(s14-effect-m1-parked-domain acl2::m5ds-phase
          acl2::m5ds-frame s14-m1-received-frame s14-effect-m1-clear-p mv-nth
          (:e mv-nth) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
          (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-service-supplies-the-actual-parked-v2-physical-effects
  (b* ((rst (car pins))
       ((mv & pre post) (s14-native-observed-rise prior pins))
       ((mv rec &) (s14-physical-record pre post edge ghost))
       ((mv & effects commit) (acl2::tp-cycle pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (not (equal (acl2::m5ds-phase pins ref) :run))
                  (implies (equal rst 1) (s14-native-non-exp-cursor-status-state-known prior)))
      (and (acl2::tp-v2-effects-okp effects (cadr rec))
           (equal (cadr rec) effects)
           (equal commit nil))))
  :hints (("Goal"
    :use ((:instance s14-effect-actual-fitted-clock-matches-original-v2-effects-and-commit-on-reset-clear-idle-append-and-launch
             (s ref))
          (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst (car pins)) (rx (cadr pins)))
          (:instance s14-released-original-nonrunning-sample-has-the-parked-effect-domain (rx (cadr pins)))
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner)
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
                 s14-routed-uart-agrees mv-nth (:e mv-nth) (:e zp) (:e binary-+)
                 car-cons cdr-cons (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
