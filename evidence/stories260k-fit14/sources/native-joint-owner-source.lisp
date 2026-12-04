(in-package "SV")
(include-book "native-observer-owner-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil)

(local
 (defthm s14-plan-lookup-of-an-original-update
   (equal (acl2::tp-get :plan (acl2::tp-set key value ref))
          (if (equal key :plan) value (acl2::tp-get :plan ref)))
   :hints (("Goal" :induct (put-assoc-equal key value ref)
     :in-theory (enable acl2::tp-get acl2::tp-set)))))

(local
 (defthmd s14-an-original-engine-commit-empties-the-plan
   (implies (and (true-listp (acl2::tp-get :plan ref)) (acl2::m5ds-commit rom ref))
     (not (acl2::tp-get :plan (mv-nth 0 (acl2::tp-engine rom ref)))))
   :hints (("Goal"
     :in-theory (e/d (acl2::m5ds-commit acl2::tp-engine acl2::tp-reply)
                     (acl2::tp-get acl2::tp-set acl2::tp-decode acl2::tp-count
                      acl2::tp-write acl2::tp-read acl2::tp-reads
                      acl2::tp-transaction acl2::tp-slot acl2::tp-frame nth len))
     :do-not-induct t))))

(defthmd s14-a-surviving-original-plan-excludes-source-commit
  (implies (and (true-listp (acl2::tp-get :plan ref))
                (acl2::tp-get :plan (acl2::m5ds-next pins edge rom ref)))
    (not (m5ds-source-commit pins rom ref)))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
             (acl2::pins pins) (acl2::s ref) (acl2::rom rom) (acl2::edge edge))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
             (acl2::rx (cadr pins)) (acl2::s ref) (acl2::k :plan))
          (:instance s14-an-original-engine-commit-empties-the-plan
             (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(m5ds-source-commit (:e member-eq) (:e equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-released-original-launch-is-exactly-the-observer-step
  (implies (equal (car pins) 1)
    (iff (equal (acl2::m5ds-phase pins ref) :launch)
         (and (not (acl2::tp-get :plan ref))
              (not (acl2::tp-get :tx ref))
              (s14-effect-m1-admit-step-p (s14-m1-received-frame ref) (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
         s14-effect-m1-admit-step-p mv-nth (:e mv-nth) (:e equal)
         (:e car) (:e cdr) (:e zp) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
