; The old fitted STORE clock uses the signed word and address of the retained transaction.
(in-package "SV")

(include-book "native-joint-store-destination" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-stores" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-phases" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-store-cache-program-sites
   (iff (member-equal pc '(38 39)) (or (equal pc 38) (equal pc 39)))
   :hints (("Goal" :in-theory (enable member-equal)))))

(local
 (defthmd s14-store-clock-positive-age-and-cache-slot
   (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                   (s14-scratch-original-write-clock rom ref))
       (and (posp (acl2::tp-get :age ref))
            (implies (member-equal pc '(38 39)) (equal (nth 3 view) 7)))))
   :hints (("Goal"
     :use (s14-intake-write-clock-uses-the-retained-original-transaction
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (pins (list 1 rx))))
     :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 38)
             (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-store-site-cursor-p s14-store-cache-program-sites posp natp (:e s14-effect-store-site)
           (:e member-equal) (:e equal) (:e <) (:e car) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-store-bus-supplies-the-v2-store-address-and-signed-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pins (list 1 rx))
       (view (m5d-vg-cursor-view prior))
       (txn (acl2::tp-get :txn ref)))
    (implies (and (equal ref (car (acl2::m5d-reference-cache-shadows-through
                                  history start-edge rom (acl2::tp-reset) nil nil)))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 txn))))
      (s14-effect-history-store-ready prior rx ref)))
  :hints (("Goal"
    :use ((:instance s14-store-clock-positive-age-and-cache-slot
            (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-every-selected-store-destination-is-the-literal-original-key
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx)))
          (:instance s14-reached-original-retained-store-word-fits-the-selected-signed-lane
            (edge start-edge) (pins (list 1 rx)))
          (:instance s14-original-retirement-bus-and-destination-supply-the-exact-v2-store
            (rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-store-clock-member-of-the-program
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-store-clock-member-of-the-observer-program
   (implies (and (natp pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-store-clock-member-of-the-program (n 104)))
     :in-theory (disable s14-native-enable-site-range (s14-native-enable-site-range) member-equal)
     :do-not-induct t))))

(local
 (defthmd s14-store-clock-is-the-original-final-slot
   (implies (s14-scratch-original-write-clock rom ref)
     (s14-m1-slot-final-p ref rom))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-original-write-clock s14-m1-slot-final-p
           s14-scratch-original-txn s14-m1-effective-txn (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-ready-nonterminal-store-emits-the-exact-single-original-write
  (b* ((pins (list 1 rx)) (txn (acl2::tp-get :txn ref))
       ((mv & pre post) (s14-native-observed-rise prior pins))
       ((mv record next-ghost) (s14-physical-record pre post edge ghost))
       ((mv & expected commit) (acl2::tp-cycle pins edge rom ref)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-m1-active-completion-p ref rom))
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-observer-live-owner-agrees ghost ref)
                  (s14-effect-history-store-ready prior rx ref))
      (and (equal (cadr record) expected)
           (equal (cadr record)
                  (list (list :write (acl2::tp-get :owner ref) (nth 2 txn) (nth 3 txn))))
           (equal commit nil)
           (equal next-ghost (list (car ghost) (append (cadr ghost) nil))))))
  :hints (("Goal"
    :use (s14-store-clock-is-the-original-final-slot
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
            (pins (list 1 rx)))
          (:instance s14-original-run-has-no-accepted-clear (pins (list 1 rx)))
          s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          (:instance s14-intake-write-clock-uses-the-retained-original-transaction)
          (:instance s14-store-clock-member-of-the-observer-program (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-store-all-original-normal-results-emit-one-measured-write-and-hold-owner
            (s ref) (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-original-running-reference-observes-only-its-phase-and-cannot-prematurely-commit
            (s ref) (pins (list 1 rx)))
          (:instance s14-original-final-age-emits-one-store-to-the-address-and-result-retained-at-issue (s ref)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          s14-effect-history-store-ready s14-observer-live-owner-agrees s14-store-lane-event
          s14-public-native-pre s14-public-native-post mv-nth (:e mv-nth) (:e zp)
          (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
