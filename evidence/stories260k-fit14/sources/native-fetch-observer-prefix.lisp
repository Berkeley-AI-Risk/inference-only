(in-package "SV")

(include-book "native-fetch-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-intake-transaction-prefix" :dir :fit14-fetch-intake
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The receiver and packet decoder update their own fields before the live
; engine runs. The first FETCH creates the transaction, and the second holds it.
(defthmd s14-fetch-original-clock-advances-age-and-keeps-the-transaction
  (let* ((age (nfix (acl2::tp-get :age ref)))
         (next (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom ref))))
    (implies (and (or (equal age 0) (equal age 1))
                  (acl2::tp-get :plan ref) (not (acl2::tp-get :tx ref))
                  (not (s14-effect-m1-clear-p (s14-m1-received-frame ref))))
             (and (equal (acl2::tp-get :age next) (+ 1 age))
                  (equal (acl2::tp-get :txn next) (s14-m1-effective-txn ref rom))
                  (equal (acl2::tp-get :owner next) (acl2::tp-get :owner ref))
                  (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
                  (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref))
                  (equal (acl2::tp-get :plan next) (acl2::tp-get :plan ref))
                  (not (acl2::tp-get :tx next)))))
  :hints (("Goal"
           :cases ((equal (nfix (acl2::tp-get :age ref)) 0))
           :in-theory (union-theories '(acl2::tp-cycle acl2::tp-dispatch acl2::tp-engine
                 s14-m1-received-frame s14-effect-m1-clear-p s14-m1-effective-txn
                 s14-m1-state-field-of-update acl2::tp-slot
                 mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund s14-fetch-qualified-observer-phase-p (prior rx ref)
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (age (nfix (acl2::tp-get :age ref))))
    (and (bitp rx) (s14-native-legal-control-statep prior)
         (s14-native-non-exp-cursor-status-state-known prior)
         (s14-effect-old-service-fields-agree prior ref)
         (acl2::tp-get :plan ref) (not (acl2::tp-get :tx ref))
         (not (s14-effect-m1-clear-p (s14-m1-received-frame ref)))
         (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
         (s14-fetch-source-cursor-p pc age view)
         (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))))

(defthmd s14-fetch-intake-rows-are-the-literal-observer-rows
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref)))
         (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
             (equal (s14-intake-ordered-rows pc prior rx)
                    (s14-order-physical-reads roles (s14-fetch-observer-table-rows pc age prior rx)))))
  :hints (("Goal"
           :use (s14-fetch-observer-qualified-phases-sample-the-checked-rows)
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                 s14-intake-ordered-rows s14-intake-capture-rows s14-effect-real-fetch-rows
                 s14-public-native-pre s14-public-native-post)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund s14-fetch-observer-rise (prior rx edge ghost)
  (s14-physical-record (s14-public-native-pre prior 1 rx)
                       (s14-public-native-post prior 1 rx) edge ghost))

(defthmd s14-fetch-literal-observer-advances-the-ordered-argument-trail
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (rows (s14-intake-ordered-rows pc prior rx))
       ((mv record next-ghost) (s14-fetch-observer-rise prior rx edge ghost))
       ((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-fetch-each-argument-routed-p (cadr (nth pc *s14-native-observer-roles*))
                    (s14-fetch-observer-table-rows pc age prior rx)
                    (s14-fetch-m1-phase-arguments ref rom)))
             (and (acl2::tp-v2-effects-okp effects (cadr record))
                  (equal commit nil)
                  (equal (cadr record) (s14-lane-events :read (car ghost) rows))
                  (equal next-ghost
                         (list (car ghost)
                               (append (if (equal age 0) nil (cadr ghost))
                                       (s14-address-history rows)))))))
  :hints (("Goal"
           :use (s14-fetch-intake-rows-are-the-literal-observer-rows
                 (:instance s14-fetch-actual-board-selects-the-unique-bank-case-for-both-original-operand-fetch-phases
                            (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))
                            (age (nfix (acl2::tp-get :age ref)))))
           :in-theory (union-theories '(s14-fetch-observer-rise s14-fetch-qualified-observer-phase-p
                 s14-fetch-observer-table-rows s14-fetch-table-roles s14-fetch-determined-site
                 nth (:e zp) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-prefix-keeps-the-program-counter-on-the-second-fetch
   (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
            (and (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
                 (equal (nth 2 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) pc)))
   :hints (("Goal"
            :use s14-intake-legal-released-prefix-reaches-the-actual-issue-view
            :in-theory (union-theories '(s14-intake-prefix-p nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                        (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-effective-transaction-at-age-one-is-the-stored-transaction
   (implies (equal (nfix (acl2::tp-get :age ref)) 1)
            (equal (s14-m1-effective-txn ref rom) (acl2::tp-get :txn ref)))
   :hints (("Goal" :in-theory (union-theories '(s14-m1-effective-txn (:e zp))
                                               (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-append-starts-an-empty-trail
   (equal (append nil xs) xs)
   :hints (("Goal" :in-theory (enable binary-append)))))

(defthmd s14-fetch-observer-appends-its-measured-addresses
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref)))
         (rows (s14-intake-ordered-rows pc prior rx)))
    (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
             (equal (mv-nth 1 (s14-fetch-observer-rise prior rx edge ghost))
                    (list (car ghost) (append (if (equal age 0) nil (cadr ghost))
                                              (s14-address-history rows))))))
  :hints (("Goal"
           :use (s14-fetch-intake-rows-are-the-literal-observer-rows
                 (:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
                            (pc (nth 2 (m5d-vg-cursor-view prior)))
                            (age (nfix (acl2::tp-get :age ref))))
                 (:instance s14-fetch-every-original-addressed-phase-reports-only-its-ordered-real-reads-and-captures-their-addresses
                            (s ref)
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                    (nfix (acl2::tp-get :age ref)) prior rx))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-fetch-observer-rise
                 s14-fetch-observer-table-rows s14-fetch-table-roles s14-fetch-determined-site
                 nth (:e zp) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-qualified-phase-advances-the-original-clock
   (let ((next (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom ref))))
     (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
              (and (equal (acl2::tp-get :age next) (1+ (nfix (acl2::tp-get :age ref))))
                   (equal (acl2::tp-get :txn next) (s14-m1-effective-txn ref rom))
                   (equal (acl2::tp-get :owner next) (acl2::tp-get :owner ref)))))
   :hints (("Goal" :use s14-fetch-original-clock-advances-age-and-keeps-the-transaction
            :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
                                       (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fetch-two-literal-clocks-retain-the-original-issued-transaction
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (age-two (s14-intake-age-two-state prior rx0 rx1))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       ((mv ref2 & &) (acl2::tp-cycle (list 1 rx1) (1+ edge) rom ref1))
       ((mv & gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       ((mv & gh2) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1))
             (and (equal (m5d-vg-cursor-view age-two) (list 1 0 pc 2 i j k ell pos limit))
                  (equal (acl2::tp-get :age ref2) 2)
                  (equal (acl2::tp-get :txn ref2) (s14-m1-effective-txn ref rom))
                  (equal (acl2::tp-get :owner ref2) (car ghost))
                  (equal gh2 (list (car ghost) (s14-intake-history-addresses pc prior rx0 rx1))))))
  :hints (("Goal"
           :use (s14-fetch-prefix-keeps-the-program-counter-on-the-second-fetch
                 s14-intake-legal-released-prefix-reaches-the-actual-issue-view
                 (:instance s14-fetch-qualified-phase-advances-the-original-clock (rx rx0))
                 (:instance s14-fetch-qualified-phase-advances-the-original-clock
                            (rx rx1) (edge (1+ edge)) (prior (s14-public-native-high prior 1 rx0))
                            (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge rom ref))))
                 (:instance s14-fetch-observer-appends-its-measured-addresses (rx rx0))
                 (:instance s14-fetch-observer-appends-its-measured-addresses
                            (rx rx1) (edge (1+ edge)) (prior (s14-public-native-high prior 1 rx0))
                            (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge rom ref)))
                            (ghost (mv-nth 1 (s14-fetch-observer-rise prior rx0 edge ghost)))))
           :in-theory (union-theories '(s14-intake-history-addresses
                 s14-fetch-effective-transaction-at-age-one-is-the-stored-transaction
                 s14-fetch-append-starts-an-empty-trail
                 (:e nfix) (:e zp) (:e equal) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
