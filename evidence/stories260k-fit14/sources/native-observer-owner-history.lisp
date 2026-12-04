(in-package "SV")
(include-book "native-joint-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-physical-next-observer-owner-is-exactly-the-sampled-release-or-start
  (let* ((released (or (equal (s14-control-sample :rst pre) 0)
                       (equal (s14-control-sample :permit pre) 0)
                       (equal (s14-control-sample :done pre) 1)))
         (started (and (equal (s14-control-sample :busy pre) 0)
                       (equal (s14-control-sample :busy post) 1))))
    (equal (car (mv-nth 1 (s14-physical-record pre post edge ghost)))
           (cond (released nil) (started edge) (t (car ghost)))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-physical-record s14-observe-verified-board-edge
              s14-observe-board-edge mv-nth (:e mv-nth) (:e zp) (:e binary-+)
              car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthm s14-lookup-of-service-owner-after-an-original-set
   (equal (acl2::tp-get :owner (acl2::tp-set key value ref))
          (if (equal key :owner) value (acl2::tp-get :owner ref)))
   :hints (("Goal" :induct (put-assoc-equal key value ref)
     :in-theory (enable acl2::tp-get acl2::tp-set)))))

(local
 (defthmd s14-original-engine-owner-is-retained-by-one-running-clock
   (equal (acl2::tp-get :owner (mv-nth 0 (acl2::tp-engine rom ref)))
          (acl2::tp-get :owner ref))
   :hints (("Goal"
     :in-theory (e/d (acl2::tp-engine acl2::tp-reply)
                    (acl2::tp-get acl2::tp-set acl2::tp-write acl2::tp-read
                     acl2::tp-decode acl2::tp-transaction acl2::tp-slot acl2::tp-count))
     :do-not-induct t))))

(local
 (defthmd s14-original-phase-always-names-a-declared-service-case
   (member-equal (acl2::m5ds-phase pins ref)
                 '(:reset :sending :clear :run :launch :append :idle))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-phase member-equal (:e equal))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-source-next-live-owner-was-started-here-or-retained
  (let* ((phase (acl2::m5ds-phase pins ref))
         (next (acl2::m5ds-next pins edge rom ref)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref) (acl2::tp-get :plan next))
      (if (equal phase :launch)
          (equal (acl2::tp-get :owner next) edge)
        (and (equal phase :run) (acl2::tp-get :plan ref)
             (equal (acl2::tp-get :owner next) (acl2::tp-get :owner ref))))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch))
    :use (s14-original-phase-always-names-a-declared-service-case
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
             (acl2::pins pins) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance acl2::m5ds-phase-idle-has-no-active-plan (acl2::pins pins) (acl2::s ref))
          (:instance s14-original-engine-owner-is-retained-by-one-running-clock
             (ref (acl2::m5ds-serial-prepared (cadr pins) ref)))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
             (acl2::k :owner) (acl2::s ref) (acl2::rx (cadr pins))))
    :in-theory (union-theories '(acl2::m5ds-exclusive-reference-owner-p
        member-equal member-eq (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-observer-live-owner-agrees (ghost ref)
  (implies (acl2::tp-get :plan ref)
    (equal (car ghost) (acl2::tp-get :owner ref))))

(defthmd s14-observer-owner-agreement-is-preserved-by-live-and-new-physical-plan-clocks
  (let* ((phase (acl2::m5ds-phase pins ref))
         (next (acl2::m5ds-next pins edge rom ref))
         (released (or (equal (s14-control-sample :rst pre) 0)
                       (equal (s14-control-sample :permit pre) 0)
                       (equal (s14-control-sample :done pre) 1)))
         (started (and (equal (s14-control-sample :busy pre) 0)
                       (equal (s14-control-sample :busy post) 1))))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-observer-live-owner-agrees ghost ref)
                  (implies (acl2::tp-get :plan next)
                    (and (not released) (iff started (equal phase :launch)))))
      (s14-observer-live-owner-agrees (mv-nth 1 (s14-physical-record pre post edge ghost)) next)))
  :hints (("Goal"
    :use (s14-physical-next-observer-owner-is-exactly-the-sampled-release-or-start
          s14-source-next-live-owner-was-started-here-or-retained)
    :in-theory (union-theories '(s14-observer-live-owner-agrees (:e equal))
             (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-observer-live-next-plan-contacts-match (pins edge rom pre post ref)
  (let* ((phase (acl2::m5ds-phase pins ref))
         (next (acl2::m5ds-next pins edge rom ref)))
    (implies (acl2::tp-get :plan next)
      (and (not (equal (s14-control-sample :rst pre) 0))
           (not (equal (s14-control-sample :permit pre) 0))
           (not (equal (s14-control-sample :done pre) 1))
           (iff (and (equal (s14-control-sample :busy pre) 0)
                     (equal (s14-control-sample :busy post) 1))
                (equal phase :launch))))))

(defun s14-observer-owner-history-ready (history prior edge rom ref)
  (if (endp history) t
    (b* ((pins (car history))
         ((mv next pre post) (s14-native-observed-rise prior pins)))
      (and (s14-observer-live-next-plan-contacts-match pins edge rom pre post ref)
           (s14-observer-owner-history-ready (cdr history) next (1+ edge) rom
               (acl2::m5ds-next pins edge rom ref))))))

(defun s14-observer-live-owner-agrees-through-history (history prior ghost edge rom ref)
  (and (s14-observer-live-owner-agrees ghost ref)
       (or (endp history)
           (b* ((pins (car history))
                ((mv next pre post) (s14-native-observed-rise prior pins))
                ((mv & ghost-next) (s14-physical-record pre post edge ghost)))
             (s14-observer-live-owner-agrees-through-history (cdr history) next ghost-next (1+ edge) rom
                (acl2::m5ds-next pins edge rom ref))))))

(local
 (defun s14-fitted-observer-owner-induct (history prior ghost edge rom ref)
   (if (endp history) (list prior ghost ref)
     (b* ((pins (car history))
          ((mv next pre post) (s14-native-observed-rise prior pins))
          ((mv & ghost-next) (s14-physical-record pre post edge ghost)))
       (s14-fitted-observer-owner-induct (cdr history) next ghost-next (1+ edge) rom
          (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-fitted-observer-owner-matches-the-original-on-every-live-history-prefix
  (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                (s14-observer-live-owner-agrees ghost ref)
                (s14-observer-owner-history-ready history prior edge rom ref))
    (s14-observer-live-owner-agrees-through-history history prior ghost edge rom ref))
  :hints (("Goal"
    :induct (s14-fitted-observer-owner-induct history prior ghost edge rom ref)
    :in-theory (union-theories '(s14-fitted-observer-owner-induct
        (:induction s14-fitted-observer-owner-induct)
        s14-observer-owner-history-ready s14-observer-live-owner-agrees-through-history
        endp mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
             (acl2::pins (car history)) (acl2::s ref) (acl2::edge edge) (acl2::rom rom))
          (:instance s14-observer-owner-agreement-is-preserved-by-live-and-new-physical-plan-clocks
             (pins (car history)) (pre (mv-nth 1 (s14-native-observed-rise prior (car history))))
             (post (mv-nth 2 (s14-native-observed-rise prior (car history))))))
    :in-theory (union-theories '(s14-fitted-observer-owner-induct
         s14-observer-owner-history-ready s14-observer-live-owner-agrees-through-history
         s14-observer-live-next-plan-contacts-match acl2::m5ds-next
         mv-nth endp (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
