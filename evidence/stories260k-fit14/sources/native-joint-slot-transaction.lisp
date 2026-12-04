; Retain the literal original transaction belonging to the fitted slot entry.
(in-package "SV")

(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-defined-m1" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-first-original-engine-clock-latches-the-entry-transaction
   (let ((next (mv-nth 0 (acl2::tp-engine rom ref))))
     (implies (and (zp (acl2::tp-get :age ref))
                   (posp (acl2::tp-get :age next)))
       (equal (acl2::tp-get :txn next)
              (s14-scratch-original-txn rom ref))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-engine acl2::tp-slot acl2::tp-reply s14-scratch-original-txn
           s14-m1-state-field-of-update acl2::nfix-when-natp
           zp posp natp (:t nfix) mv-nth (:e mv-nth)
           (:e posp) (:e zp) (:e equal) (:e binary-+) (:e <) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-first-running-service-clock-retains-the-literal-original-entry-transaction
  (let ((next (acl2::m5ds-next pins edge rom ref)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (acl2::tp-get :plan next) (posp (acl2::tp-get :age next))
                  (zp (acl2::tp-get :age ref)))
      (equal (acl2::tp-get :txn next) (s14-scratch-original-txn rom ref))))
  :hints (("Goal"
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          (:instance acl2::m5ds-original-cycle-on-a-running-clock-is-precisely-the-prepared-engine
            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance s14-first-original-engine-clock-latches-the-entry-transaction
            (ref (acl2::m5ds-serial-prepared (cadr pins) ref))))
    :in-theory (union-theories '(s14-scratch-original-txn
          acl2::m5ds-serial-preparation-preserves-original-engine-registers
          (:e member-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-fitted-slot-retains-original-entry-transaction-p (witness rom ref)
  (implies (and (acl2::tp-get :plan ref) (posp (acl2::tp-get :age ref)))
    (equal (acl2::tp-get :txn ref)
           (s14-scratch-original-txn rom (cadr witness)))))

(defthmd s14-literal-service-keeps-the-original-transaction-of-the-recorded-fitted-slot
  (implies (and (s14-fitted-slot-retains-original-entry-transaction-p witness rom ref)
                (acl2::m5ds-exclusive-reference-owner-p ref))
    (s14-fitted-slot-retains-original-entry-transaction-p
      (s14-fitted-slot-history-next pins prior ref witness) rom
      (acl2::m5ds-next pins edge rom ref)))
  :hints (("Goal"
    :cases ((zp (acl2::tp-get :age ref)) (acl2::tp-get :plan ref))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          s14-first-running-service-clock-retains-the-literal-original-entry-transaction
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-fitted-slot-retains-original-entry-transaction-p
          s14-fitted-slot-history-next zp posp car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
