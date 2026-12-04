; A positive-age original slot has a predecessor from the same instruction.
(in-package "SV")

(include-book "native-joint-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-m1-uart-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-service-owner-exclusive" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "routed-service-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "routed-service-running" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-arithmetic-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-engine-positive-age-retains-the-original-slot-fields
   (let ((next (mv-nth 0 (acl2::tp-engine rom ref))))
     (implies (posp (acl2::tp-get :age next))
       (and (equal (acl2::tp-get :age next) (1+ (nfix (acl2::tp-get :age ref))))
            (equal (acl2::tp-get :plan next) (acl2::tp-get :plan ref))
            (equal (acl2::tp-get :index next) (acl2::tp-get :index ref))
            (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref))
            (implies (posp (acl2::tp-get :age ref))
              (equal (acl2::tp-get :txn next) (acl2::tp-get :txn ref))))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply acl2::tp-slot
           s14-m1-state-field-of-update acl2::nfix-when-natp zp posp natp
           (:t nfix) mv-nth (:e mv-nth)
           (:e zp) (:e equal) (:e binary-+) (:e <) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-positive-age-original-service-successor-retains-its-slot-fields
  (let ((next (acl2::m5ds-next pins edge rom ref)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (acl2::tp-get :plan next) (posp (acl2::tp-get :age next)))
      (and (equal (acl2::m5ds-phase pins ref) :run)
           (equal (car pins) 1)
           (equal (acl2::tp-get :age next) (1+ (nfix (acl2::tp-get :age ref))))
           (equal (acl2::tp-get :plan next) (acl2::tp-get :plan ref))
           (equal (acl2::tp-get :index next) (acl2::tp-get :index ref))
           (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
           (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref))
           (implies (posp (acl2::tp-get :age ref))
             (equal (acl2::tp-get :txn next) (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref))
          (:instance s14-engine-positive-age-retains-the-original-slot-fields
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(acl2::m5ds-phase acl2::m5d-reference-cursor
          acl2::m5ds-serial-preparation-preserves-original-engine-registers
          (:e member-equal) member-equal (:e posp) (:e equal) car-cons cdr-cons cons-equal)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-original-running-service-clock-qualifies-the-real-arithmetic-interval
  (implies (and (s14-joint-service-sample-ready pins rom prior ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (s14-reached-arithmetic-interval-p prior (list (cadr pins))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-service-sample-ready
          m5ds-running-storage-and-health m5d-rkv-healthy-clock
          s14-reached-arithmetic-interval-p endp car-cons cdr-cons (:e endp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
