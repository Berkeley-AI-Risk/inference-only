(in-package "SV")

(include-book "native-fetch-observer-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :dir :fit14-fetch-effects
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-fetch-history-first-two-samples-are-the-literal-records
  (b* (((mv record0 gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       (middle (s14-public-native-high prior 1 rx0))
       ((mv record1 &) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1)))
     (equal (s14-physical-history (list (list 1 rx0) (list 1 rx1)) prior ghost edge)
            (list record0 record1)))
  :hints (("Goal" :in-theory (union-theories '(s14-physical-history s14-fetch-observer-rise
                     s14-public-native-pre s14-public-native-post s14-public-native-high
                     (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
                   (theory 'minimal-theory)) :do-not-induct t)))

(defund s14-fetch-history-fitted-bank-data-p (prior rx ref)
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref))))
    (s14-fetch-history-bank-providers-p *s14-fetch-history-banks*
      (s14-fetch-history-positions-at-clock prior ref)
      (s14-fetch-observer-table-rows pc age prior rx))))

(defthmd s14-fetch-history-one-physical-fetch-supplies-v2-readiness
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-history-fitted-bank-data-p prior rx ref))
      (and (s14-fitted-fetch-payloads-agree-with-original-instruction prior rx rom ref)
           (s14-effect-history-fetch-ready prior rx rom ref))))
  :hints (("Goal"
           :use s14-fetch-history-per-bank-data-supplies-the-exact-original-payload
           :in-theory (union-theories '(s14-fetch-history-fitted-bank-data-p
                  s14-fetch-qualified-observer-phase-p s14-effect-history-fetch-ready
                  s14-fitted-fetch-payloads-agree-with-original-instruction)
                (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-history-order-does-not-change-the-bank-data
   (equal (s14-fetch-history-bank-providers-p banks positions (s14-order-physical-reads roles rows))
          (s14-fetch-history-bank-providers-p banks positions rows))
   :hints (("Goal" :induct (len banks)
            :in-theory (enable s14-fetch-history-table-providers-are-invariant-under-row-order)))))

(defthmd s14-fetch-history-ordered-intake-rows-preserve-the-bank-data
  (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-history-fitted-bank-data-p prior rx ref))
      (s14-fetch-history-bank-providers-p *s14-fetch-history-banks*
          (s14-fetch-history-positions-at-clock prior ref)
          (s14-intake-ordered-rows pc prior rx))))
  :hints (("Goal"
           :use (s14-fetch-intake-rows-are-the-literal-observer-rows
                 (:instance s14-fetch-history-order-does-not-change-the-bank-data
                   (banks *s14-fetch-history-banks*)
                   (roles (cadr (nth (nth 2 (m5d-vg-cursor-view prior)) *s14-native-observer-roles*)))
                   (positions (s14-fetch-history-positions-at-clock prior ref))
                   (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                          (nfix (acl2::tp-get :age ref)) prior rx))))
           :in-theory (union-theories '(s14-fetch-history-fitted-bank-data-p)
                (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun s14-fetch-history-scheduled-role-coverage-p (roles banks0 banks1)
  (if (endp roles)
      t
    (let ((bank (s14-role-name (car roles))))
      (and (symbolp bank)
           (or (eq bank :immediate) (member-eq bank banks0) (member-eq bank banks1))
           (s14-fetch-history-scheduled-role-coverage-p (cdr roles) banks0 banks1)))))

(local
 (defun s14-fetch-history-site-role-coverage-p (pc)
   (s14-fetch-history-scheduled-role-coverage-p
     (cadr (nth pc *s14-native-observer-roles*))
     (s14-operand-fetch-banks-at-age pc 0)
     (s14-operand-fetch-banks-at-age pc 1))))

(local
 (defun s14-fetch-history-all-role-coverage-p (n)
   (if (zp n)
       t
     (and (s14-fetch-history-site-role-coverage-p (1- n))
          (s14-fetch-history-all-role-coverage-p (1- n))))))

(local (assert-event (s14-fetch-history-all-role-coverage-p 104)))

(local
 (defthmd s14-fetch-history-site-has-its-scheduled-role-coverage
   (implies (and (natp pc) (natp n) (< pc n)
                 (s14-fetch-history-all-role-coverage-p n))
            (s14-fetch-history-site-role-coverage-p pc))
   :hints (("Goal" :induct (s14-fetch-history-all-role-coverage-p n)
             :in-theory (e/d (s14-fetch-history-all-role-coverage-p)
                             (s14-fetch-history-site-role-coverage-p)))
           ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(local
 (defthmd s14-fetch-history-member-of-keys-means-row-exists
   (implies (and (alistp rows) (member-equal bank (strip-cars rows)))
            (assoc-equal bank rows))
   :hints (("Goal" :induct (len rows)))))

(local
 (defthm s14-fetch-history-role-scheduled-means-row-exists
   (implies (and (alistp rows) (member-equal bank banks)
                 (subsetp-equal banks (strip-cars rows)))
            (assoc-equal bank rows))
   :hints (("Goal"
            :use (s14-fetch-history-member-of-keys-means-row-exists
                  (:instance acl2::subsetp-member (acl2::a bank) (x banks) (y (strip-cars rows))))
            :in-theory (theory 'minimal-theory)
            :do-not-induct t))))

(local
 (defthmd s14-fetch-history-role-schedules-supply-ordered-rows
   (implies (and (alistp rows0) (alistp rows1)
                 (subsetp-equal banks0 (strip-cars rows0))
                 (subsetp-equal banks1 (strip-cars rows1))
                 (s14-fetch-history-scheduled-role-coverage-p roles banks0 banks1))
     (s14-fetch-history-roles-have-read-or-immediate-p roles
       (s14-order-physical-reads full-roles rows0)
       (s14-order-physical-reads full-roles rows1)))
   :hints (("Goal" :induct (len roles)
            :in-theory (e/d (s14-fetch-history-scheduled-role-coverage-p
                              s14-fetch-history-roles-have-read-or-immediate-p
                              s14-fetch-history-order-preserves-row-lookup)
                             (s14-role-name assoc-equal s14-order-physical-reads strip-cars))))))

(local
 (defthmd s14-fetch-qualified-clock-has-a-supported-counter
   (let ((pc (nth 2 (m5d-vg-cursor-view prior))))
     (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
       (and (natp pc) (< pc 104))))
   :hints (("Goal" :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
                                               (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-aligned-clock-age-is-its-prior-native-age
   (implies (s14-fetch-reference-cursor-aligned-p prior ref)
     (equal (acl2::tp-get :age ref) (nth 3 (m5d-vg-cursor-view prior))))
   :hints (("Goal" :use s14-fetch-history-aligned-phase-has-the-literal-template-transaction
                    :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-fetch-history-intake-views-have-the-same-counter-and-the-two-ages
   (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
      (and (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
           (equal (nth 3 (m5d-vg-cursor-view prior)) 0)
           (equal (nth 2 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) pc)
           (equal (nth 3 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) 1)
           (equal (nth 4 (m5d-vg-cursor-view prior)) i)
           (equal (nth 4 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) i)
           (equal (nth 5 (m5d-vg-cursor-view prior)) j)
           (equal (nth 5 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) j)
           (equal (nth 6 (m5d-vg-cursor-view prior)) k)
           (equal (nth 6 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) k)
           (equal (nth 7 (m5d-vg-cursor-view prior)) ell)
           (equal (nth 7 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) ell)
           (equal (nth 8 (m5d-vg-cursor-view prior)) pos)
           (equal (nth 8 (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))) pos)))
   :hints (("Goal" :use s14-intake-legal-released-prefix-reaches-the-actual-issue-view
                    :in-theory (union-theories '(s14-intake-prefix-p nth (:e zp) (:e binary-+)
                                                 car-cons cdr-cons)
                                                (theory 'minimal-theory))
                    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-history-first-live-reference-clock-holds-ram-and-tape
   (let ((next (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom ref))))
     (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
       (and (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
   :hints (("Goal" :use s14-fetch-original-clock-advances-age-and-keeps-the-transaction
                    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
                                                (theory 'minimal-theory))))))

(defthmd s14-fetch-history-every-role-is-immediate-or-has-a-scheduled-observer-row
  (b* ((middle (s14-public-native-high prior 1 rx0))
       (rom (acl2::stories260k-fixed-rom))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-reference-cursor-aligned-p middle ref1))
      (s14-fetch-history-roles-have-read-or-immediate-p roles
        (s14-intake-ordered-rows pc prior rx0)
        (s14-intake-ordered-rows pc middle rx1))))
  :hints (("Goal"
           :use ((:instance s14-fetch-history-site-has-its-scheduled-role-coverage (n 104))
                 s14-fetch-history-intake-views-have-the-same-counter-and-the-two-ages
                 (:instance s14-fetch-qualified-clock-has-a-supported-counter (rx rx0))
                 s14-fetch-aligned-clock-age-is-its-prior-native-age
                 (:instance s14-fetch-aligned-clock-age-is-its-prior-native-age
                   (prior (s14-public-native-high prior 1 rx0))
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-history-table-rows-have-the-scheduled-banks (rx rx0))
                 (:instance s14-fetch-history-table-rows-have-the-scheduled-banks
                   (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-intake-rows-are-the-literal-observer-rows (rx rx0))
                 (:instance s14-fetch-intake-rows-are-the-literal-observer-rows
                   (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-history-role-schedules-supply-ordered-rows
                   (roles (cadr (nth pc *s14-native-observer-roles*)))
                   (full-roles (cadr (nth pc *s14-native-observer-roles*)))
                   (rows0 (s14-fetch-observer-table-rows pc 0 prior rx0))
                   (rows1 (s14-fetch-observer-table-rows pc 1 (s14-public-native-high prior 1 rx0) rx1))
                   (banks0 (s14-operand-fetch-banks-at-age pc 0))
                   (banks1 (s14-operand-fetch-banks-at-age pc 1))))
           :in-theory (union-theories '((:e s14-fetch-history-all-role-coverage-p) (:e natp) s14-fetch-history-site-role-coverage-p
                 (:e nfix) (:e zp) (:e binary-+) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-both-observer-fetches-supply-age-two-intake
  (b* ((rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high prior 1 rx0))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       ((mv ref2 & &) (acl2::tp-cycle (list 1 rx1) (1+ edge) rom ref1))
       ((mv & gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       ((mv & gh2) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape))
       (args (cadr tx)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-reference-cursor-aligned-p middle ref1)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-fetch-history-fitted-bank-data-p prior rx0 ref)
                  (s14-fetch-history-fitted-bank-data-p middle rx1 ref1)
                  (s14-fetch-history-intake-contacts-p roles args reads0 prior rx0 rx1 rx2))
      (and (s14-effect-history-fetch-ready prior rx0 rom ref)
           (s14-effect-history-fetch-ready middle rx1 rom ref1)
           (equal (acl2::tp-get :age ref2) 2)
           (equal (acl2::tp-get :txn ref2) tx)
           (equal (cadr (acl2::tp-get :txn ref2)) args)
           (equal gh2 (list (car ghost) (s14-intake-history-addresses pc prior rx0 rx1)))
           (s14-intake-transaction-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit ram rom tape))))
  :hints (("Goal"
           :use (s14-fetch-history-every-role-is-immediate-or-has-a-scheduled-observer-row
                 s14-fetch-history-age-two-transaction-is-the-actual-original-slot
                 s14-fetch-history-intake-views-have-the-same-counter-and-the-two-ages
                 (:instance s14-fetch-qualified-clock-has-a-supported-counter (rx rx0))
                 (:instance s14-fetch-history-one-physical-fetch-supplies-v2-readiness (rx rx0))
                 (:instance s14-fetch-history-one-physical-fetch-supplies-v2-readiness
                   (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-history-ordered-intake-rows-preserve-the-bank-data (rx rx0))
                 (:instance s14-fetch-history-ordered-intake-rows-preserve-the-bank-data
                   (prior (s14-public-native-high prior 1 rx0)) (rx rx1)
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction)
                 (:instance s14-fetch-history-aligned-phase-has-the-literal-template-transaction
                   (prior (s14-public-native-high prior 1 rx0))
                   (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref))))
                 (:instance s14-fetch-history-first-live-reference-clock-holds-ram-and-tape
                   (rx rx0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-fetch-history-exact-transaction-prefix-for-the-retained-original-arguments
                   (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
                   (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s14-fetch-history-positions-at-clock (:e zp) (:e binary-+) (:e nfix)
                 (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
