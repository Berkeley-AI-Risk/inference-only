(in-package "SV")
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-selected-fetch" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-issue" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-store" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-retire" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-offslot" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-effect-history-fetch-ready (prior rx rom ref)
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (site (s14-fetch-determined-site pc age prior rx))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (rows (s14-effect-sample-port-locations
              (s14-fetch-table-ports site (s14-fetch-site-layer view)) nil pre post)))
    (and (s14-fetch-source-cursor-p pc age view)
         (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior))
         (s14-fetch-each-argument-routed-p (s14-fetch-table-roles site) rows
                                          (s14-fetch-m1-phase-arguments ref rom)))))

(defund s14-effect-history-issue-ready (prior rx ghost ref)
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (class (s14-ordinary-approved-engine pc))
       (op (s14-issue-fitted-code pc))
       (fetched (s14-issue-previous-fetch-arguments pc pre ghost))
       (consumed (s14-native-issued-arguments class op fetched pre post))
       (txn (acl2::tp-get :txn ref)))
    (and (s14-phase-slow-ready-p pc prior rx)
         (not (s14-native-issue-differences class op fetched pre post))
         (equal fetched consumed)
         (equal (s14-issue-consumed-code class op pre) (car txn))
         (equal consumed (cadr txn))
         (equal (s14-issue-destination-address-from-the-port pc pre) (nth 2 txn)))))

(defund s14-effect-history-store-ready (prior rx ref)
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (pre (s14-public-native-pre prior 1 rx))
       (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*))
       (txn (acl2::tp-get :txn ref)))
    (and (s14-store-site-cursor-p pc view)
         (not (s14-event-cursor-can-complete view))
         (equal (s14-lane-address lane t pre) (nth 2 txn))
         (equal (s14-lane-word lane t pre) (nth 3 txn)))))

(defund s14-effect-history-retire-ready (prior rx rom ref)
  (b* ((pre (s14-public-native-pre prior 1 rx))
       (env (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
    (and (s14-effect-native-retire-p prior 1 rx)
         (s14-m1-terminal-max-entry ref)
         (equal (s14-retire-best-write-value pre) (s14-m1-final-best ref))
         (equal (svex-env-lookup "winner" env) (s14-m1-retained-winner ref rom))
         (equal (svex-env-lookup "length" env) (len (acl2::tp-get :tape ref))))))

; Use the reference slot and terminal tests to choose the provider. Two
; numerical ages are reserved for writeback. At the other engine's age, the
; fitted cursor must select the certified quiet path.
(defund s14-effect-history-sample-ready (pins prior ghost rom ref)
  (and (s14-joint-service-sample-ready pins rom prior ref)
       (implies (equal (car pins) 1)
         (s14-native-non-exp-cursor-status-state-known prior))
       (implies (equal (acl2::m5ds-phase pins ref) :run)
         (let ((rx (cadr pins))
               (age (nfix (acl2::tp-get :age ref))))
           (cond ((or (equal age 0) (equal age 1))
                  (s14-effect-history-fetch-ready prior rx rom ref))
                 ((equal age 2)
                  (s14-effect-history-issue-ready prior rx ghost ref))
                 ((or (equal age 7) (equal age 127))
                  (cond ((s14-m1-active-completion-p ref rom)
                         (s14-effect-history-retire-ready prior rx rom ref))
                        ((s14-m1-slot-final-p ref rom)
                         (s14-effect-history-store-ready prior rx ref))
                        (t (s14-offslot-cursor-p (nth 2 (m5d-vg-cursor-view prior))
                                                 (m5d-vg-cursor-view prior)))))
                 (t t))))))

(local
 (defthmd s14-effect-phase-site-number-in-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
            :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-effect-phase-site-number-is-in-the-original-program
   (implies (and (natp pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal" :use ((:instance s14-effect-phase-site-number-in-range (n 104)))
            :in-theory (disable s14-native-enable-site-range
                                (s14-native-enable-site-range) member-equal)
            :do-not-induct t))))

(local
 (defthmd s14-effect-running-progress-supplies-phase-coordinates
   (implies (s14-progress-domain view)
     (and (equal (nth 0 view) 1)
          (equal (nth 1 view) 0)
          (natp (nth 2 view))
          (< (nth 2 view) 104)
          (natp (nth 3 view))))
   :hints (("Goal" :in-theory
     (e/d (s14-progress-domain unsigned-byte-p integer-range-p natp)
          (s14-progress-decode (tau-system)))
     :do-not-induct t))))

(local
 (defund s14-effect-history-matched-clock (pins prior ghost edge rom ref)
   (b* (((mv & pre post) (s14-native-observed-rise prior pins))
        ((mv record &) (s14-physical-record pre post edge ghost))
        ((mv & effects &) (acl2::tp-cycle pins edge rom ref)))
     (acl2::tp-v2-effects-okp effects (cadr record)))))

(local
 (defund s14-effect-history-running-controls (prior rx ghost ref)
   (b* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)))
     (and (bitp rx)
          (s14-native-legal-control-statep prior)
          (s14-native-non-exp-cursor-status-state-known prior)
          (s14-effect-old-service-fields-agree prior ref)
          (acl2::tp-get :plan ref)
          (not (acl2::tp-get :tx ref))
          (not (s14-effect-m1-clear-p (s14-m1-received-frame ref)))
          (natp pc) (< pc 104)
          (member-equal pc (reverse (s14-native-enable-site-range 104)))
          (equal (nth 0 view) 1)
          (equal (nth 1 view) 0)
          (equal (nth 3 view) (nfix (acl2::tp-get :age ref)))
          (equal (car ghost) (acl2::tp-get :owner ref))))))

(local
 (defthmd s14-effect-ready-sample-has-the-joint-service-and-typed-cursor-inputs
   (implies (s14-effect-history-sample-ready pins prior ghost rom ref)
     (and (s14-joint-service-sample-ready pins rom prior ref)
          (implies (equal (car pins) 1)
            (s14-native-non-exp-cursor-status-state-known prior))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-history-sample-ready)
                                (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthm s14-effect-ready-running-sample-has-the-actual-phase-controls
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (s14-observer-live-owner-agrees ghost ref)
                 (s14-effect-history-sample-ready pins prior ghost rom ref)
                 (equal (acl2::m5ds-phase pins ref) :run))
     (and (equal pins (list 1 (cadr pins)))
          (s14-effect-history-running-controls prior (cadr pins) ghost ref)))
   :rule-classes nil
   :hints (("Goal"
     :use (s14-effect-ready-sample-has-the-joint-service-and-typed-cursor-inputs
           s14-joint-running-effect-cursor-and-transaction-are-the-original
           s14-joint-running-clock-supplies-original-effect-owner-and-permit
           (:instance s14-effect-running-progress-supplies-phase-coordinates
                      (view (m5d-vg-cursor-view prior)))
           (:instance s14-effect-phase-site-number-is-in-the-original-program
                      (pc (nth 2 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories
        '(s14-effect-history-running-controls s14-joint-service-sample-ready
          s14-observer-live-owner-agrees acl2::nfix natp
          (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-fetch-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (or (equal (nfix (acl2::tp-get :age ref)) 0)
                      (equal (nfix (acl2::tp-get :age ref)) 1))
                  (s14-effect-history-fetch-ready prior rx rom ref))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-fetch-actual-board-selects-the-unique-bank-case-for-both-original-operand-fetch-phases
                     (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))
                     (age (nfix (acl2::tp-get :age ref)))))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-effect-history-fetch-ready
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-issue-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (equal (nfix (acl2::tp-get :age ref)) 2)
                  (s14-effect-history-issue-ready prior rx ghost ref))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-issue-original-m1v2-comparison-at-every-site-exposes-the-actual-source-and-consumer-operand-obligations
                     (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-effect-history-issue-ready s14-issue-native-m1-site-clock-p
         s14-phase-issue-cursor-p acl2::nfix natp
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-store-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (s14-m1-slot-final-p ref rom)
                  (not (s14-m1-active-completion-p ref rom))
                  (s14-effect-history-store-ready prior rx ref))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-store-ordinary-m1v2-at-all-104-sites-reduces-to-owner-address-and-result
                     (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-effect-history-store-ready
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-retire-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (s14-effect-history-retire-ready prior rx rom ref))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-effect-final-native-m1v2-comparison-reduces-to-owner-best-winner-and-tape-length
                     (s ref)))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-effect-history-retire-ready
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-hold-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (s14-effect-m1-interior-age-p (nfix (acl2::tp-get :age ref))))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-effect-ordinary-active-hold-is-original-v2-quiet-and-holds-its-fetch-history
                     (s ref)))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-effect-history-offslot-clock-matches
   (implies (and (s14-effect-history-running-controls prior rx ghost ref)
                  (or (equal (nfix (acl2::tp-get :age ref)) 7)
                      (equal (nfix (acl2::tp-get :age ref)) 127))
                  (not (s14-m1-slot-final-p ref rom))
                  (s14-offslot-cursor-p (nth 2 (m5d-vg-cursor-view prior))
                                        (m5d-vg-cursor-view prior)))
     (s14-effect-history-matched-clock (list 1 rx) prior ghost edge rom ref))
   :hints (("Goal"
     :use ((:instance s14-effect-m1-and-board-are-both-quiet-on-the-writeback-age-of-the-other-engine-length
                     (s ref) (pc (nth 2 (m5d-vg-cursor-view prior)))))
     :in-theory (union-theories
        '(s14-effect-history-matched-clock s14-effect-history-running-controls
          s14-public-native-pre s14-public-native-post
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-effect-phase-ready-clock-matches-the-literal-v2-record
  (b* (((mv & pre post) (s14-native-observed-rise prior pins))
       ((mv record &) (s14-physical-record pre post edge ghost))
       ((mv & effects &) (acl2::tp-cycle pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-effect-history-sample-ready pins prior ghost rom ref))
      (acl2::tp-v2-effects-okp effects (cadr record))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run))
    :in-theory (theory 'minimal-theory))
   ("Subgoal 2"
    :use (s14-joint-service-supplies-the-actual-parked-v2-physical-effects
          s14-effect-ready-sample-has-the-joint-service-and-typed-cursor-inputs)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal 1"
    :use (s14-effect-ready-running-sample-has-the-actual-phase-controls
          (:instance s14-effect-history-fetch-clock-matches (rx (cadr pins)))
          (:instance s14-effect-history-issue-clock-matches (rx (cadr pins)))
          (:instance s14-effect-history-store-clock-matches (rx (cadr pins)))
          (:instance s14-effect-history-retire-clock-matches (rx (cadr pins)))
          (:instance s14-effect-history-hold-clock-matches (rx (cadr pins)))
          (:instance s14-effect-history-offslot-clock-matches (rx (cadr pins))))
    :in-theory (union-theories
       '(s14-effect-history-sample-ready s14-effect-history-matched-clock
         s14-effect-m1-interior-age-p s14-m1-active-completion-p
         (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
