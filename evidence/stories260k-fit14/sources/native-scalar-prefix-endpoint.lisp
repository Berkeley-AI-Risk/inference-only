; Discharge the scalar clock inputs at an aligned literal service endpoint.
(in-package "SV")

(include-book "native-scalar-service-world" :dir :fit14-destination-context
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scalar-store-destination" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-scalar-prefix-winner-clock-p (view)
  (and (equal (nth 3 view) 7)
       (or (equal (nth 2 view) 101) (equal (nth 2 view) 102))))

(defund s14-scalar-prefix-selected-store-p (bank rom prior ref)
  (or (and (s14-scratch-original-write-clock rom ref)
           (equal (nth 2 (acl2::tp-get :txn ref)) (list bank)))
      (s14-scalar-prefix-winner-clock-p (m5d-vg-cursor-view prior))))

(defund s14-scalar-prefix-selected-data-p (bank pins rom prior ref)
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (age (nth 3 view)))
    (implies (equal (acl2::m5ds-phase pins ref) :run)
      (and (implies (or (equal age 0) (equal age 1))
             (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
           (implies (s14-scalar-prefix-selected-store-p bank rom prior ref)
             (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                    (loghead 64 (nth 3 (acl2::tp-get :txn ref)))))))))

(local
 (defthmd s14-scalar-prefix-write-clock-uses-the-retained-transaction
   (implies (s14-scratch-original-write-clock rom ref)
     (equal (s14-scratch-original-txn rom ref) (acl2::tp-get :txn ref)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-original-write-clock
           s14-scratch-original-txn acl2::tp-slot
           member-equal (:e member-equal) (:e zp) (:e binary-+) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-running-scalar-write-retains-the-scheduled-original-destination
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (equal (acl2::m5ds-phase pins ref) :run)
                (bitp (cadr pins)) (equal pins (list 1 (cadr pins)))
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-scratch-original-write-clock rom ref)
                (not (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))))
    (and (s14-retained-scalar-destination-matches-the-scheduled-bank-p bank prior rom ref)
         (equal (cadr (s14-scalar-clock-word bank prior 1 (cadr pins)))
                (if (equal (nth 2 (acl2::tp-get :txn ref)) (list bank)) 1 0))))
  :hints (("Goal"
    :use (s14-aligned-nonterminal-scalar-write-strobe-selects-the-original-template-bank
          s14-aligned-nonterminal-scalar-write-selects-the-retained-original-destination
          s14-scalar-prefix-write-clock-uses-the-retained-transaction)
    :in-theory (union-theories '(s14-retained-scalar-destination-matches-the-scheduled-bank-p
          s14-joint-public-and-storage-alignment (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (svex-env-lookup *s14-winner-clock-enable-name* pre)
                  (if (s14-scalar-prefix-winner-clock-p view) 1 0))
           (implies (s14-scalar-prefix-winner-clock-p view)
             (s14-scratch-original-write-clock rom ref)))))
  :hints (("Goal"
    :use (s14-aligned-original-running-clock-has-released-physical-permit
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
          (:instance s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots
            (rx (cadr pins))))
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 101)
            (equal (nth 2 (m5d-vg-cursor-view prior)) 102))
    :in-theory (union-theories '(s14-scalar-prefix-winner-clock-p
          s14-joint-public-and-storage-alignment s14-progress-domain
          unsigned-byte-p integer-range-p natp nth (:e nth) (:e <) (:e zp)
          (:t nfix) (:e s14-effect-store-site) (:e equal) (:e car) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-terminal-scalar-result-selects-only-the-retained-best
  (let ((view (m5d-vg-cursor-view prior)))
    (implies (and (bitp (cadr pins)) (equal pins (list 1 (cadr pins)))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-event-cursor-can-complete view))
      (and (equal (nth 2 (acl2::tp-get :txn ref)) '(:best))
           (not (s14-scalar-prefix-winner-clock-p view))
           (equal (s14-scalar-prefix-selected-store-p bank rom prior ref) (equal bank :best)))))
  :hints (("Goal"
    :use ((:instance s14-aligned-terminal-service-clock-retires-the-original-max-entry (rx (cadr pins)))
          s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-aligned-terminal-service-clockp s14-m1-terminal-max-entry
          s14-event-cursor-can-complete s14-scalar-prefix-winner-clock-p s14-scalar-prefix-selected-store-p
          (:e s14-effect-store-site) (:e nth) (:e zp) (:e binary-+)
          (:e equal) (:e car) car-cons cdr-cons cons-equal)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-scalar-prefix-running-selected-data-supplies-both-result-cuts
   (implies (and (equal pins (list 1 (cadr pins))) (bitp (cadr pins))
                 (s14-joint-public-and-storage-alignment rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run)
                 (s14-scalar-prefix-selected-data-p bank pins rom prior ref))
     (and (s14-scalar-service-result-cut-p bank pins prior rom ref)
          (s14-winner-service-result-cut-p pins rom prior ref)))
   :hints (("Goal"
     :use (s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
           s14-scalar-prefix-write-clock-uses-the-retained-transaction)
     :in-theory (union-theories '(s14-scalar-prefix-selected-data-p s14-scalar-prefix-selected-store-p
           s14-scalar-service-result-cut-p s14-winner-service-result-cut-p
           s14-joint-public-and-storage-alignment
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-scalar-endpoint-supplies-the-exact-literal-clock
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (equal pins (list (car pins) (cadr pins))) (bitp (car pins)) (bitp (cadr pins))
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (acl2::m5ds-exclusive-reference-owner-p ref)
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-scalar-prefix-selected-data-p bank pins rom prior ref))
    (and (s14-scalar-service-clock-inputs-p bank pins rom prior phase ref)
         (s14-scalar-literal-clock-history-inputs-p bank (list pins) edge rom prior phase ref)
         (s14-native-winner-bits-known
           (s14-public-native-high prior (car pins) (cadr pins)))))
  :hints (("Goal"
    :use (s14-running-scalar-write-retains-the-scheduled-original-destination
          s14-scalar-prefix-running-selected-data-supplies-both-result-cuts
          s14-scalar-service-inputs-give-the-original-clock-qualifier-and-public-winner
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-scalar-prefix-selected-data-p
          s14-scalar-service-clock-inputs-p s14-scalar-literal-clock-history-inputs-p
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-two-running-winner-updates-use-the-retained-original-low-nine
  (let ((rx (cadr pins)))
    (implies (and (equal pins (list 1 rx)) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-scalar-prefix-winner-clock-p (m5d-vg-cursor-view prior))
                  (s14-scalar-prefix-selected-data-p bank pins rom prior ref))
      (equal (svex-env-lookup (s14-public-register-key "winner")
                              (s14-public-native-high prior 1 rx))
             (loghead 9 (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use (s14-scalar-prefix-running-selected-data-supplies-both-result-cuts
          s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
          s14-aligned-running-service-clock-derives-the-joined-winner-mask
          s14-scalar-prefix-write-clock-uses-the-retained-transaction)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
