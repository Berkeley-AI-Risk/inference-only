(in-package "SV")
(include-book "native-joint-command-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-permit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-owner-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-launch-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthm s14-literal-positive-blocks-are-a-proper-plan
   (implies (acl2::m5d-positive-blocks plan) (true-listp plan))
   :hints (("Goal" :induct (acl2::m5d-positive-blocks plan)
                    :in-theory (enable acl2::m5d-positive-blocks)))))

(local
 (defthmd s14-joint-cursor-invariant-has-a-proper-original-plan
   (implies (s14-joint-service-agrees rom prior phase ref)
      (true-listp (acl2::tp-get :plan ref)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
           m5ds-cache-engine-invariant acl2::m5d-engine-valid
           s14-literal-positive-blocks-are-a-proper-plan (:e true-listp))
         (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-original-run-and-launch-are-released-without-clear
   (implies (member-eq (acl2::m5ds-phase pins ref) '(:run :launch))
      (equal (car pins) 1))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
           (:instance acl2::m5ds-phase-launch-or-append-is-idle (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(member-eq member-equal (:e equal) (:e car) (:e cdr))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-joint-ready-clock-provides-the-actual-observer-owner-contacts
  (b* (((mv & pre post) (s14-native-observed-rise prior pins)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref))
      (s14-observer-live-next-plan-contacts-match pins edge rom pre post ref)))
  :hints (("Goal"
    :cases ((acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref)))
    :use (s14-source-next-live-owner-was-started-here-or-retained
          s14-joint-cursor-invariant-has-a-proper-original-plan
          s14-original-run-and-launch-are-released-without-clear
          s14-a-surviving-original-plan-excludes-source-commit
          s14-released-original-launch-is-exactly-the-observer-step
          s14-joint-released-command-observes-reset-and-the-original-clear-permit
          s14-joint-noncancelled-command-samples-the-literal-source-done
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-effect-real-service-busy-rises-exactly-on-original-m1-step
            (s ref) (rx (cadr pins)))
          (:instance s14-uart-projection-uses-only-the-two-sampled-input-pins
            (sample pins)))
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
         s14-routed-uart-agrees s14-observer-live-next-plan-contacts-match
         s14-public-native-pre s14-public-native-post mv-nth (:e mv-nth)
         (:e bitp) (:e equal) member-eq member-equal (:e zp) (:e binary-+)
         car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defun s14-joint-observer-owner-induct (history edge rom prior phase ref)
   (if (endp history) (list prior phase ref)
       (let* ((pins (car history)) (rst (car pins)) (rx (cadr pins)))
         (s14-joint-observer-owner-induct (cdr history) (1+ edge) rom
          (s14-public-native-high prior rst rx)
          (s14-routed-uart-phase-next prior phase rst rx)
          (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-joint-ready-history-provides-the-actual-observer-owner-history
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-history-ready history edge rom prior ref))
    (s14-observer-owner-history-ready history prior edge rom ref))
  :hints (("Goal" :induct (s14-joint-observer-owner-induct history edge rom prior phase ref)
    :in-theory (union-theories '(s14-joint-observer-owner-induct
       (:induction s14-joint-observer-owner-induct)
       s14-joint-service-history-ready s14-observer-owner-history-ready
       endp car-cons cdr-cons mv-nth (:e mv-nth) (:e binary-+) (:e zp))
      (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
              (pins (car history)))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
              (sample (car history)))
          (:instance s14-joint-ready-clock-provides-the-actual-observer-owner-contacts
              (pins (car history))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-all-joint-ready-prefixes-carry-the-actual-original-owner-tag
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-history-ready history edge rom prior ref)
                (s14-observer-live-owner-agrees ghost ref))
    (s14-observer-live-owner-agrees-through-history history prior ghost edge rom ref))
  :hints (("Goal"
    :use (s14-joint-ready-history-provides-the-actual-observer-owner-history
          s14-fitted-observer-owner-matches-the-original-on-every-live-history-prefix)
    :in-theory (union-theories '(s14-joint-service-agrees s14-routed-uart-agrees)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
