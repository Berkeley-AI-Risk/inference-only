; Join the actual observer record to the retained ISSUE transaction at age two.
(in-package "SV")

(include-book "native-issue-reached-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-issue-sampled-operands-p (pc prior rx ghost txn)
  (let* ((pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (class (s14-ordinary-approved-engine pc))
         (op (s14-issue-fitted-code pc))
         (fetched (s14-issue-previous-fetch-arguments pc pre ghost)))
    (and (s14-phase-slow-ready-p pc prior rx)
         (equal fetched (cadr txn))
         (equal fetched (s14-native-issued-arguments class op fetched pre post))
         (not (s14-native-issue-differences class op fetched pre post))
         (equal (s14-issue-consumed-code class op pre) (car txn)))))

(local
 (defthmd s14-active-age-two-progress-is-the-fitted-issue-cursor
   (implies (and (s14-progress-domain view) (equal (nth 3 view) 2))
     (s14-phase-issue-cursor-p (nth 2 view) view))
   :hints (("Goal"
     :in-theory (union-theories '(s14-progress-domain s14-phase-issue-cursor-p
           nth unsigned-byte-p integer-range-p nfix natp
           (:e zp) (:e binary-+) (:e equal) (:e expt))
        (theory 'minimal-theory))
     :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t))))

(defthmd s14-reached-age-two-issue-has-the-literal-active-owner-and-clock
  (let ((pc (nth 2 (m5d-vg-cursor-view prior))) (pins (list 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (acl2::tp-get :age ref) 2)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-phase-slow-ready-p pc prior rx))
      (and (equal (car ghost) (acl2::tp-get :owner ref))
           (s14-issue-native-m1-site-clock-p ref pc prior rx))))
  :hints (("Goal"
    :use ((:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor (pins (list 1 rx)))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original (pins (list 1 rx)))
          (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-active-age-two-progress-is-the-fitted-issue-cursor
            (view (m5d-vg-cursor-view prior)))
          s14-each-released-issue-selects-the-actual-write-port-address)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          s14-observer-live-owner-agrees s14-issue-native-m1-site-clock-p
          (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(local
 (defthmd s14-age-two-original-source-emits-exactly-the-retained-issue-and-no-commit
   (let ((txn (acl2::tp-get :txn ref)) (pins (list 1 rx)))
     (implies (and (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2))
       (and (equal (mv-nth 1 (acl2::tp-cycle pins edge rom ref))
                   (list (list :issue (acl2::tp-get :owner ref) (car txn) (cadr txn) (nth 2 txn))))
            (equal (mv-nth 2 (acl2::tp-cycle pins edge rom ref)) nil))))
   :hints (("Goal"
     :use ((:instance s14-original-running-reference-observes-only-its-phase-and-cannot-prematurely-commit
              (s ref) (pins (list 1 rx)))
           (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
           (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins (list 1 rx)) (acl2::s ref)))
     :in-theory (union-theories '(s14-m1-instruction-effects s14-m1-active-completion-p
           s14-m1-slot-final-p s14-m1-effective-txn acl2::tp-slot acl2::m5ds-phase member-equal
           (:e member-equal) (:e nfix) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-matching-known-issue-operands-emit-the-original-singleton-with-no-diagnostic
   (let* ((pre (s14-public-native-pre prior 1 rx))
          (post (s14-public-native-post prior 1 rx))
          (class (s14-ordinary-approved-engine pc)) (op (s14-issue-fitted-code pc))
          (fetched (s14-issue-previous-fetch-arguments pc pre ghost))
          (dst (s14-issue-destination-address-from-the-port pc pre)))
     (implies (and (s14-issue-sampled-operands-p pc prior rx ghost txn) (equal dst (nth 2 txn)))
       (equal (s14-issue-original-board-output class op fetched dst (car ghost) pre post)
              (list (list :issue (car ghost) (car txn) (cadr txn) (nth 2 txn))))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-issue-sampled-operands-p s14-issue-original-board-output
           s14-issue-clocked-consumer-word-event s14-issue-all-physical-operand-checks
           s14-issued-field binary-append (:e binary-append) endp (:e endp)
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-age-two-issues-supply-v2-readiness-and-the-exact-literal-record
  (b* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (base (s14-public-native-base 1 rx prior))
       ((mv & pre post) (s14-native-observed-rise prior pins))
       ((mv record next-ghost) (s14-physical-record pre post edge ghost))
       ((mv & expected commit) (acl2::tp-cycle pins edge rom ref))
       (txn (acl2::tp-get :txn ref)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (m5d-vg-healthy-contacts prior rx) (m5d-vg-known-words base)
                  (s14-issue-sampled-operands-p pc prior rx ghost txn))
      (and (s14-effect-history-issue-ready prior rx ghost ref)
           (equal (cadr record) expected)
           (equal (cadr record) (list (list :issue (acl2::tp-get :owner ref)
                                           (car txn) (cadr txn) (nth 2 txn))))
           (equal commit nil)
           (equal next-ghost (list (car ghost) (append (cadr ghost) nil))))))
  :hints (("Goal"
    :use (s14-all-reached-age-two-issue-addresses-match-the-retained-original-destination
          (:instance s14-reached-age-two-issue-has-the-literal-active-owner-and-clock (rx rx))
          s14-age-two-original-source-emits-exactly-the-retained-issue-and-no-commit
          (:instance s14-matching-known-issue-operands-emit-the-original-singleton-with-no-diagnostic
            (pc (nth 2 (m5d-vg-cursor-view prior))) (txn (acl2::tp-get :txn ref)))
          (:instance s14-issue-physical-record-at-all-104-ordinary-sites-is-the-live-authenticated-consumer-transaction
            (pc (nth 2 (m5d-vg-cursor-view prior))) (s ref)))
    :in-theory (union-theories '(s14-effect-history-issue-ready s14-issue-sampled-operands-p
         s14-public-native-pre s14-public-native-post mv-nth (:e mv-nth) (:e zp)
         (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
