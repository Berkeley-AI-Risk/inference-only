; Discharge the sampled ISSUE inputs using the two certified operand providers.
(in-package "SV")

(include-book "native-issue-literal-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-slow-issue-history" :dir :fit14-slow :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-history" :dir :fit14-short :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-issue-ordered-intake" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defund s14-issue-site-provider-count (pc)
   (+ (if (member-equal pc *s14-short-issue-sites*) 1 0)
      (if (member-equal pc *s14-div-sites*) 1 0)
      (if (member-equal pc *s14-root-sites*) 1 0))))

(local
 (defun s14-issue-one-provider-per-site-p (pcs)
   (if (endp pcs) t
     (and (equal (s14-issue-site-provider-count (car pcs)) 1)
          (s14-issue-one-provider-per-site-p (cdr pcs))))))

(assert-event
 (and (equal (len *s14-short-issue-sites*) 84)
      (equal (len *s14-div-sites*) 17)
      (equal (len *s14-root-sites*) 3)
      (no-duplicatesp-equal (append *s14-short-issue-sites* *s14-div-sites* *s14-root-sites*))
      (s14-issue-one-provider-per-site-p (reverse (s14-native-enable-site-range 104)))
      (member-equal 103 *s14-short-issue-sites*)))

(local
 (defthmd s14-issue-provider-cover-of-a-listed-pc
   (implies (and (member-equal pc pcs) (s14-issue-one-provider-per-site-p pcs))
     (equal (s14-issue-site-provider-count pc) 1))
   :hints (("Goal"
     :induct (s14-issue-one-provider-per-site-p pcs)
     :in-theory (union-theories '(s14-issue-one-provider-per-site-p
            (:induction s14-issue-one-provider-per-site-p)
            member-equal endp car-cons cdr-cons (:e endp) (:e equal))
         (theory 'minimal-theory))))))

(defthmd s14-every-original-issue-site-belongs-to-exactly-one-checked-engine-provider
  (implies (member-equal pc (reverse (s14-native-enable-site-range 104)))
    (equal (+ (if (member-equal pc *s14-short-issue-sites*) 1 0)
              (if (member-equal pc *s14-div-sites*) 1 0)
              (if (member-equal pc *s14-root-sites*) 1 0)) 1))
  :hints (("Goal"
    :use ((:instance s14-issue-provider-cover-of-a-listed-pc
            (pcs (reverse (s14-native-enable-site-range 104)))))
    :in-theory (union-theories '(s14-issue-site-provider-count
           (:e s14-issue-one-provider-per-site-p)
           (:e reverse) (:e s14-native-enable-site-range))
       (theory 'minimal-theory))
    :do-not-induct t)))

(defund s14-issue-held-fetch-roles-match-p (pc prior rx ghost)
  (s14-short-issue-held-sources-p
    (cadr (nth pc *s14-native-observer-roles*))
    (cadr ghost) (s14-public-native-pre prior 1 rx)
    (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))

(defund s14-issue-short-selected-data-p (pc prior rx txn)
  (let ((base (s14-public-native-base 1 rx prior)))
    (and (equal (svex-eval (s14-short-issue-live-guard pc) base) 1)
         (s14-physical-issue-source-domain pc (s14-fast-age-two-payload base))
         (s14-short-issue-arguments-fit-p (s14-ordinary-approved-engine pc)
                                          (s14-issue-fitted-code pc) (cadr txn)))))

(defund s14-issue-slow-selected-data-p (pc prior rx rootp txn)
  (let ((args (cadr txn)) (base (s14-public-native-base 1 rx prior)))
    (and (equal (svex-eval (s14-intake-iterative-live-data-guard pc) base) 1)
         (s14-reached-iterative-idle-p rootp prior)
         (s14-slow-issue-original-input-domain-p rootp (cadar args) (cadadr args))
         (or rootp (s14-slow-issue-selected-denominator-positive-p prior rx)))))

(local
 (defthmd s14-history-issue-ready-includes-the-sampled-operand-conditions
   (implies (s14-effect-history-issue-ready prior rx ghost ref)
     (s14-issue-sampled-operands-p (nth 2 (m5d-vg-cursor-view prior)) prior rx ghost
                                    (acl2::tp-get :txn ref)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-history-issue-ready s14-issue-sampled-operands-p
                    (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-intake-prefix-supplies-the-actual-age-two-view
   (implies (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
     (and (equal (m5d-vg-cursor-view (s14-intake-age-two-state entry rx0 rx1))
                 (list 1 0 pc 2 i j k ell pos limit))
          (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))))
   :hints (("Goal"
     :use ((:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
             (prior entry) (rx2 rx)))
     :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p s14-intake-transaction-prefix-p)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-intake-prefix-supplies-the-actual-age-two-pc
   (implies (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
     (equal (nth 2 (m5d-vg-cursor-view (s14-intake-age-two-state entry rx0 rx1))) pc))
   :hints (("Goal"
     :use s14-issue-intake-prefix-supplies-the-actual-age-two-view
     :in-theory (union-theories '(nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-checked-short-issue-provider-supplies-the-original-sampled-operands
  (let* ((prior (s14-intake-age-two-state entry rx0 rx1))
         (pre (s14-public-native-pre prior 1 rx)) (txn (acl2::tp-get :txn ref)))
    (implies (and (member-equal pc *s14-short-issue-sites*)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost)
                  (s14-issue-short-selected-data-p pc prior rx txn)
                  (equal (s14-issue-destination-address-from-the-port pc pre) (nth 2 txn)))
      (s14-issue-sampled-operands-p pc prior rx ghost txn)))
  :hints (("Goal"
    :use (s14-issue-intake-prefix-supplies-the-actual-age-two-pc
          (:instance s14-short-issue-original-transaction-provides-effect-history-issue-ready
            (prior entry) (rx2 rx) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-history-issue-ready-includes-the-sampled-operand-conditions
            (prior (s14-intake-age-two-state entry rx0 rx1))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p s14-issue-held-fetch-roles-match-p
          s14-issue-short-selected-data-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-issue-slow-arguments-are-original-address-and-value-pairs
   (s14-short-issue-argument-list-p (s14-slow-issue-arguments rootp aa a ba b))
   :hints (("Goal"
     :in-theory (union-theories '(s14-short-issue-argument-list-p s14-slow-issue-arguments
                     (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-checked-slow-issue-provider-supplies-the-original-sampled-operands
  (let* ((prior (s14-intake-age-two-state entry rx0 rx1))
         (pre (s14-public-native-pre prior 1 rx))
         (txn (acl2::tp-get :txn ref)))
    (implies (and (booleanp rootp) (member-equal pc (if rootp *s14-root-sites* *s14-div-sites*))
                  (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref)
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost)
                  (s14-issue-slow-selected-data-p pc prior rx rootp txn)
                  (equal (s14-issue-destination-address-from-the-port pc pre) (nth 2 txn)))
      (s14-issue-sampled-operands-p pc prior rx ghost txn)))
  :hints (("Goal"
    :cases ((equal rootp t))
    :use (s14-issue-intake-prefix-supplies-the-actual-age-two-pc
          s14-slow-issue-literal-transaction-supplies-op-and-argument-shape
          (:instance s14-issue-slow-arguments-are-original-address-and-value-pairs
            (aa (caar (cadr (acl2::tp-get :txn ref)))) (a (cadar (cadr (acl2::tp-get :txn ref))))
            (ba (caadr (cadr (acl2::tp-get :txn ref)))) (b (cadadr (cadr (acl2::tp-get :txn ref)))))
          (:instance s14-short-issue-retained-addresses-and-held-sources-reconstruct-the-original-arguments
            (prior entry) (rx2 rx) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fit14-twenty-slow-issue-sites-supply-v2-history-issue-readiness (rx2 rx))
          (:instance s14-history-issue-ready-includes-the-sampled-operand-conditions
            (prior (s14-intake-age-two-state entry rx0 rx1))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p s14-issue-held-fetch-roles-match-p
          s14-issue-slow-selected-data-p s14-slow-issue-intake-ready-p booleanp (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-issue-alignment-supplies-the-original-slow-cursor
   (let ((prior (s14-intake-age-two-state entry rx0 rx1)) (pins (list 1 rx)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref))
       (s14-slow-issue-cursor-aligned-p pc i j k ell pos limit rom ref)))
   :hints (("Goal"
     :use (s14-issue-intake-prefix-supplies-the-actual-age-two-view
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref))
           (:instance m5d-running-hardware-has-the-source-coordinate (age 2)))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-slow-issue-cursor-aligned-p s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t))))

(defund s14-issue-selected-engine-data-p (pc prior rx txn)
  (if (member-equal pc *s14-short-issue-sites*)
      (s14-issue-short-selected-data-p pc prior rx txn)
    (s14-issue-slow-selected-data-p pc prior rx (if (member-equal pc *s14-root-sites*) t nil) txn)))

(defthmd s14-all-104-reached-issue-records-follow-from-the-two-checked-fetches
  (b* ((prior (s14-intake-age-two-state entry rx0 rx1)) (pins (list 1 rx))
       ((mv & pre post) (s14-native-observed-rise prior pins))
       ((mv record &) (s14-physical-record pre post edge ghost))
       ((mv & expected commit) (acl2::tp-cycle pins edge rom ref)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (s14-issue-ordered-fetch-intake-p entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
                  (s14-issue-held-fetch-roles-match-p pc prior rx ghost)
                  (s14-issue-selected-engine-data-p pc prior rx (acl2::tp-get :txn ref)))
      (and (s14-effect-history-issue-ready prior rx ghost ref)
           (equal (cadr record) expected)
           (equal commit nil))))
  :hints (("Goal"
    :cases ((member-equal pc *s14-short-issue-sites*) (member-equal pc *s14-root-sites*))
    :use (s14-issue-intake-prefix-supplies-the-actual-age-two-pc
          (:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor
            (prior (s14-intake-age-two-state entry rx0 rx1)) (pins (list 1 rx)))
          (:instance s14-each-released-issue-selects-the-actual-write-port-address
            (prior (s14-intake-age-two-state entry rx0 rx1)))
          s14-every-original-issue-site-belongs-to-exactly-one-checked-engine-provider
          s14-issue-alignment-supplies-the-original-slow-cursor
          (:instance s14-all-reached-age-two-issue-addresses-match-the-retained-original-destination
            (prior (s14-intake-age-two-state entry rx0 rx1)))
          s14-checked-short-issue-provider-supplies-the-original-sampled-operands
          (:instance s14-checked-slow-issue-provider-supplies-the-original-sampled-operands
            (rootp (if (member-equal pc *s14-root-sites*) t nil)))
          (:instance s14-reached-age-two-issues-supply-v2-readiness-and-the-exact-literal-record
            (prior (s14-intake-age-two-state entry rx0 rx1))))
    :in-theory (union-theories '(s14-issue-selected-engine-data-p
              (:e booleanp) (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
