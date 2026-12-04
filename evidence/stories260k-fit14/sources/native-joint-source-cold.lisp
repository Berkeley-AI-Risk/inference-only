; The literal public service starts a cold-safe source plan on every accepted
; STEP and preserves its earlier genuine writes until the plan terminates.
(in-package "SV")

(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-original-service-cold-state-p (ref marks)
  (implies (acl2::tp-get :plan ref)
    (and (acl2::s14-cold-current-cursor-ready ref marks)
         (acl2::s14-cold-latched-destination ref))))

(defund s14-original-service-cold-marks-next (pins rom ref marks)
  (if (equal (acl2::m5ds-phase pins ref) :run)
      (acl2::s14-cold-actual-instruction-markers marks rom
        (acl2::m5ds-serial-prepared (cadr pins) ref))
    nil))

(local
 (defthmd s14-bounded-tape-and-cache-produce-a-positive-suffix
   (implies (and (natp start) (natp length) (< start length) (<= length 128))
     (and (posp (- length start)) (<= (+ start (- length start)) 128)))))

(local
 (defthmd s14-aligned-original-launch-has-a-positive-bounded-position-count
   (let* ((start (nfix (acl2::tp-get :cached ref)))
          (length (len (acl2::tp-get :tape ref)))
          (count (- length start)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :launch))
       (and (natp start) (posp count) (<= (+ start count) 128))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-launch-has-admitted-length
              (acl2::pins pins) (acl2::s ref))
           (:instance s14-bounded-tape-and-cache-produce-a-positive-suffix
              (start (nfix (acl2::tp-get :cached ref))) (length (len (acl2::tp-get :tape ref)))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-native-legal-control-statep
                      s14-logical-tape-counts-agree s14-mode-valid s14-fitted-public-mode
                      natp (:t len) (:t nfix) (:e <) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-launch-establishes-the-original-cold-plan
   (let ((next (acl2::m5ds-next pins edge rom ref)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :launch))
       (s14-original-service-cold-state-p next nil)))
   :hints (("Goal"
     :use (s14-aligned-original-launch-has-a-positive-bounded-position-count
           (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
             (acl2::s ref) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
           (:instance acl2::s14-cold-initial-state-for-all-accepted-original-plans
             (acl2::s (acl2::m5ds-next pins edge rom ref))
             (acl2::start (nfix (acl2::tp-get :cached ref)))
             (acl2::count (- (len (acl2::tp-get :tape ref))
                              (nfix (acl2::tp-get :cached ref))))))
     :in-theory (union-theories '(s14-original-service-cold-state-p acl2::m5d-reference-cursor
                  acl2::s14-cold-latched-destination car-cons cdr-cons cons-equal
                  (:e equal) (:e nfix) (:e zp))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-serial-preparation-preserves-the-plan-and-cold-proofs
   (let ((prepared (acl2::m5ds-serial-prepared rx ref)))
     (and (equal (acl2::tp-get :plan prepared) (acl2::tp-get :plan ref))
          (equal (acl2::s14-cold-current-cursor-ready prepared marks)
                 (acl2::s14-cold-current-cursor-ready ref marks))
          (equal (acl2::s14-cold-latched-destination prepared)
                 (acl2::s14-cold-latched-destination ref))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::s14-cold-current-cursor-ready acl2::s14-cold-latched-destination
                   acl2::s14-cold-decoded-destination acl2::s14-cold-current-decode
                   acl2::m5ds-serial-preparation-preserves-original-engine-registers
                   (:e member-equal) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-running-original-service-preserves-its-cold-plan
   (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                 (s14-joint-service-agrees rom prior phase ref)
                 (s14-original-service-cold-state-p ref marks))
     (s14-original-service-cold-state-p (acl2::m5ds-next pins edge rom ref)
       (s14-original-service-cold-marks-next pins rom ref marks)))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
           (:instance s14-serial-preparation-preserves-the-plan-and-cold-proofs (rx (cadr pins)))
           (:instance acl2::s14-cold-safety-advances-at-every-original-engine-clock
             (acl2::s (acl2::m5ds-serial-prepared (cadr pins) ref)) (acl2::rom rom) (acl2::marks marks))
           (:instance acl2::s14-every-original-engine-clock-preserves-the-latched-m1-destination
             (acl2::s (acl2::m5ds-serial-prepared (cadr pins) ref)) (acl2::rom rom)))
     :in-theory (union-theories '(s14-original-service-cold-state-p s14-original-service-cold-marks-next
                   s14-joint-service-agrees s14-routed-uart-agrees acl2::m5ds-exclusive-reference-owner-p
                   (:e equal) (:e mv-nth) (:t acl2::m5d-positive-blocks))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-aligned-parked-original-service-has-no-live-next-plan
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (not (member-eq (acl2::m5ds-phase pins ref) '(:run :launch))))
     (not (acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref))))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom)))
     :in-theory (union-theories '(s14-joint-service-agrees s14-routed-uart-agrees
                   acl2::m5ds-exclusive-reference-owner-p acl2::m5ds-phase
                   member-equal (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-original-service-clock-preserves-earlier-source-definitions
  (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-original-service-cold-state-p ref marks))
    (s14-original-service-cold-state-p (acl2::m5ds-next pins edge rom ref)
      (s14-original-service-cold-marks-next pins rom ref marks)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use (s14-launch-establishes-the-original-cold-plan
          s14-running-original-service-preserves-its-cold-plan
          s14-aligned-parked-original-service-has-no-live-next-plan)
    :in-theory (union-theories '(s14-original-service-cold-state-p s14-original-service-cold-marks-next
                   s14-joint-public-and-storage-alignment member-equal (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
