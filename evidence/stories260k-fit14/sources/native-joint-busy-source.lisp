(in-package "SV")
(include-book "native-joint-owner-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-legal-original-engine-retains-a-plan-until-commit
   (implies (and (true-listp (acl2::tp-get :plan ref))
                 (consp (acl2::tp-get :plan ref)))
     (iff (acl2::tp-get :plan (mv-nth 0 (acl2::tp-engine rom ref)))
          (not (acl2::m5ds-commit rom ref))))
   :hints (("Goal"
     :in-theory (e/d (acl2::m5ds-commit acl2::tp-engine acl2::tp-reply s14-m1-state-field-of-update)
                     (acl2::tp-get acl2::tp-set acl2::tp-decode acl2::tp-count
                      acl2::tp-write acl2::tp-read acl2::tp-reads
                      acl2::tp-transaction acl2::tp-slot acl2::tp-frame nth len))
     :do-not-induct t))))

(local
 (defthm s14-source-positive-block-list-is-proper
   (implies (acl2::m5d-positive-blocks plan) (true-listp plan))
   :hints (("Goal" :induct (acl2::m5d-positive-blocks plan)
                    :in-theory (enable acl2::m5d-positive-blocks)))))

(local
 (defthmd s14-busy-source-plan-is-proper-when-the-joint-cursor-agrees
   (implies (and (acl2::tp-get :plan ref) (m5ds-cache-engine-invariant rom prior ref))
     (and (true-listp (acl2::tp-get :plan ref)) (consp (acl2::tp-get :plan ref))))
   :hints (("Goal" :in-theory (union-theories '(m5ds-cache-engine-invariant acl2::m5d-engine-valid
            s14-source-positive-block-list-is-proper) (theory 'minimal-theory))
                    :do-not-induct t))))

(defthmd s14-joint-original-running-clock-keeps-the-plan-exactly-until-source-done
  (implies (and (m5ds-cache-engine-invariant rom prior ref)
                (equal (acl2::m5ds-phase pins ref) :run))
    (iff (acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref))
         (not (m5ds-source-commit pins rom ref))))
  :hints (("Goal"
    :use (s14-busy-source-plan-is-proper-when-the-joint-cursor-agrees
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
            (acl2::rx (cadr pins)) (acl2::s ref) (acl2::k :plan))
          (:instance s14-legal-original-engine-retains-a-plan-until-commit
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(m5ds-source-commit (:e member-eq) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-original-released-clock-is-never-reset
   (implies (equal (car pins) 1)
     (not (equal (acl2::m5ds-phase pins ref) :reset)))
   :hints (("Goal" :in-theory (union-theories '(acl2::m5ds-phase (:e equal))
                           (theory 'minimal-theory))
                    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-released-owner-changes-exactly-on-launch-clear-or-done
  (let ((plan (acl2::tp-get :plan ref))
        (service-phase (acl2::m5ds-phase pins ref)))
    (implies (and (equal (car pins) 1) (acl2::m5ds-exclusive-reference-owner-p ref)
                  (m5ds-cache-engine-invariant rom prior ref))
      (iff (acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref))
           (or (equal service-phase :launch)
               (and plan (not (equal service-phase :clear))
                         (not (m5ds-source-commit pins rom ref)))))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run)
            (equal (acl2::m5ds-phase pins ref) :launch)
            (equal (acl2::m5ds-phase pins ref) :clear))
    :use (s14-joint-original-running-clock-keeps-the-plan-exactly-until-source-done
          s14-original-released-clock-is-never-reset
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance acl2::m5ds-launch-next-has-the-exact-new-model-cursor-and-storage
            (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
            (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge)))
    :in-theory (union-theories '(acl2::m5d-engine-valid m5ds-source-commit
          member-eq member-equal (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
