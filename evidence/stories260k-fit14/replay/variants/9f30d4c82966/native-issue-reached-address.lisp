; Match the selected fitted age-two destination to the actual retained transaction.
(in-package "SV")

(include-book "native-issue-cache-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-store-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :dir :fit14-joint :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-phases" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defthmd s14-aligned-age-two-source-supplies-the-fitted-address-cursor
  (let ((view (m5d-vg-cursor-view prior)) (rx (cadr pins)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (acl2::tp-get :age ref) 2))
      (and (s14-progress-domain view) (equal (nth 3 view) 2)
           (s14-fitted-owner-inputs-known prior 1 rx))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-native-legal-control-statep
          (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-age-two-original-engine-has-no-retirement
   (implies (equal (acl2::tp-get :age ref) 2)
     (equal (acl2::m5ds-commit rom ref) nil))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5ds-commit acl2::tp-engine acl2::tp-slot
           (:e zp) (:e nfix) (:e binary-+) (:e equal) mv-nth (:e mv-nth) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-issue-cursor-age-is-the-fourth-field
   (equal (nth 3 view) (cadddr view))
   :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(defthmd s14-aligned-age-two-issue-needs-only-the-sampled-health-and-known-status-for-service-readiness
  (let ((pins (list 1 rx)) (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (equal (acl2::tp-get :age ref) 2)
                  (m5d-vg-healthy-contacts prior rx) (m5d-vg-known-words env))
      (s14-joint-service-sample-ready pins rom prior ref)))
  :hints (("Goal"
    :use ((:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor (pins (list 1 rx)))
          (:instance s14-aligned-original-running-clock-has-released-physical-permit (pins (list 1 rx)))
          (:instance s14-event-routed-one-pre (rst 1))
          (:instance s14-issue-cursor-age-is-the-fourth-field (view (m5d-vg-cursor-view prior)))
          s14-legal-public-state-types-every-fitted-cache-write-port
          (:instance s14-age-two-original-engine-has-no-retirement
             (ref (acl2::m5ds-serial-prepared rx ref)))
          (:instance acl2::m5ds-serial-preparation-preserves-original-engine-registers
             (acl2::k :age) (acl2::rx rx) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-sample-ready
          m5ds-terminal-winner-input m5ds-source-commit m5ds-running-storage-and-health
          m5d-rkv-healthy-clock m5d-vg-uncancelled m5d-rkv-store-value-aligned m5d-rkv-store-event
          (:e member-equal) (:e bitp) (:e equal) mv-nth (:e mv-nth) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defund s14-issue-template-destination-covered-p (pc)
   (let ((bank (caadr (nth pc *s14-pc-insns*))))
     (case pc (38 (equal bank :kc)) (39 (equal bank :vc))
       (otherwise (or (assoc-eq bank acl2::*s14-scratch-layout*)
                      (assoc-eq bank *s14-physical-scalar-registers*)))))))

(local
 (defun s14-issue-template-destinations-are-covered-p (pcs)
   (if (endp pcs) t
     (and (s14-issue-template-destination-covered-p (car pcs))
          (s14-issue-template-destinations-are-covered-p (cdr pcs))))))

(assert-event
 (and (equal (len *s14-pc-insns*) 104)
      (s14-issue-template-destinations-are-covered-p (reverse (s14-native-enable-site-range 104)))
      (equal (cadr (nth 103 *s14-pc-insns*)) '(:best))))

(local
 (defthmd s14-listed-issue-template-destination-is-covered
   (implies (and (member-equal pc pcs) (s14-issue-template-destinations-are-covered-p pcs))
     (s14-issue-template-destination-covered-p pc))
   :hints (("Goal"
     :induct (s14-issue-template-destinations-are-covered-p pcs)
     :in-theory (union-theories '(s14-issue-template-destinations-are-covered-p
           (:induction s14-issue-template-destinations-are-covered-p)
           member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-original-issue-template-chooses-the-ordinary-board-write-bank
   (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
          (bank (caadr (s14-scratch-board-instruction prior rx))))
     (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
                   (not (equal pc 38)) (not (equal pc 39)))
       (or (assoc-eq bank acl2::*s14-scratch-layout*)
           (assoc-eq bank *s14-physical-scalar-registers*))))
   :hints (("Goal"
     :use (s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
           (:instance s14-listed-issue-template-destination-is-covered
             (pc (nth 2 (m5d-vg-cursor-view prior))) (pcs (reverse (s14-native-enable-site-range 104)))))
     :in-theory (union-theories '(s14-scratch-board-instruction s14-issue-template-destination-covered-p nth (:e zp) (:e nfix)
         (:e s14-issue-template-destinations-are-covered-p) (:e reverse)
         (:e s14-native-enable-site-range) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-age-two-uses-the-original-retained-inflight-transaction
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run)
                 (equal (acl2::tp-get :age ref) 2))
     (equal (acl2::m5d-inflight rom ref) (acl2::tp-get :txn ref)))
   :hints (("Goal"
     :use ((:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
     :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
           m5ds-cache-engine-invariant acl2::m5d-engine-valid (:e zp) (:e nfix) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-cache-site-selects-its-real-layer-bank-at-issue
   (let ((pc (nth 2 view)) (ell (nth 7 view)))
     (implies (and (or (equal pc 38) (equal pc 39)) (natp ell) (< ell 5))
       (and (bitp (m5d-rkv-bank ell))
            (equal (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)
                   (s14-kv-store-observer-row (equal pc 39) (m5d-rkv-bank ell))))))
   :hints (("Goal"
     :cases ((equal (nth 2 view) 38) (equal (nth 7 view) 4))
     :in-theory (union-theories '(s14-store-original-port s14-kv-store-observer-row
           m5d-rkv-bank natp (:e bitp) (:e s14-effect-store-site) (:e nth)
           (:e binary-+) (:e <) (:e nfix) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-age-two-cache-source-transaction-has-the-literal-three-index-key
   (implies (and (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit)
                 (or (equal pc 38) (equal pc 39)) (m5d-rkv-index-p ell pos i))
     (equal (nth 2 (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
            (list (if (equal pc 39) :vc :kc) ell pos i)))
   :hints (("Goal"
     :cases ((equal pc 38))
     :use ((:instance acl2::m5d-cache-copy-is-the-current-actual-source-transaction
               (acl2::pc pc) (acl2::age 2) (acl2::i i) (acl2::j j) (acl2::k k)
               (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
               (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
           (:instance acl2::m5d-actual-m1-cache-copy-value-and-destination
               (acl2::ell ell) (acl2::pos pos) (acl2::lane i) (acl2::ram ram)
               (acl2::rom rom) (acl2::tape tape) (acl2::valuep (equal pc 39))))
     :in-theory (e/d (m5d-rkv-index-p unsigned-byte-p integer-range-p natp)
                    (acl2::m5d-live-coordinate-p acl2::m5d-cursor-transaction
                     acl2::m5d-source-kv-copy acl2::tp-read (tau-system)))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-cache-issue-write-port-names-the-retained-original-destination
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
         (pre (s14-public-native-pre prior 1 rx))
         (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (or (equal pc 38) (equal pc 39)))
      (equal (s14-lane-address lane t pre) (nth 2 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use ((:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor (pins (list 1 rx)))
          (:instance s14-aligned-original-running-clock-has-released-physical-permit (pins (list 1 rx)))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original (pins (list 1 rx)))
          (:instance s14-reached-age-two-uses-the-original-retained-inflight-transaction (pins (list 1 rx)))
          (:instance s14-active-issue-cursor-digits-fit-the-packed-destination-domain
            (view (m5d-vg-cursor-view prior)))
          (:instance s14-cache-site-selects-its-real-layer-bank-at-issue (view (m5d-vg-cursor-view prior)))
          s14-age-two-cache-issue-address-is-the-packed-row-of-the-real-write-port
          (:instance s14-age-two-cache-source-transaction-has-the-literal-three-index-key
            (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fit14-kv-store-row-decodes-to-its-original-coordinate
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))))
          (:instance s14-kv-store-observer-address-decodes-the-real-known-write-bus
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment m5d-rkv-index-p
          unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e booleanp)
          (:e member-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(defthmd s14-all-reached-age-two-issue-addresses-match-the-retained-original-destination
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
         (pre (s14-public-native-pre prior 1 rx))
         (env (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (m5d-vg-healthy-contacts prior rx) (m5d-vg-known-words env))
      (equal (s14-issue-destination-address-from-the-port pc pre)
             (nth 2 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 38) (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
    :use ((:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor (pins (list 1 rx)))
          s14-each-released-issue-selects-the-actual-write-port-address
          s14-aligned-age-two-issue-needs-only-the-sampled-health-and-known-status-for-service-readiness
          s14-reached-cache-issue-write-port-names-the-retained-original-destination
          s14-original-issue-template-chooses-the-ordinary-board-write-bank
          (:instance s14-selected-ordinary-store-lane-address-is-the-retained-original-key (pins (list 1 rx))))
    :in-theory (union-theories '(s14-store-original-port s14-scratch-original-txn
          (:e zp) (:e nfix) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))

(local
 (defthmd s14-pc-103-selected-lane-has-the-singleton-best-key
   (equal (s14-lane-address
            (nth (s14-store-original-port 103 view) acl2::*s14-native-event-lanes*) t pre)
          '(:best))
   :hints (("Goal"
     :in-theory (union-theories '(s14-store-original-port s14-lane-address
           s14-probe-address s14-probe-word (:e s14-effect-store-site)
           (:e natp) (:e member-equal) (:e endp) (:e zp) (:e nfix)
           (:e nth) (:e equal) (:e binary-+) (:e car) (:e cdr))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-terminal-issue-address-is-the-original-best-key
  (let* ((pins (list 1 rx)) (view (m5d-vg-cursor-view prior))
         (physical (s14-issue-destination-address-from-the-port
                    103 (s14-public-native-pre prior 1 rx))))
    (implies (and (bitp rx) (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2)
                  (equal (nth 2 view) 103)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior)))
      (and (equal physical '(:best))
           (equal (nth 2 (acl2::tp-get :txn ref)) '(:best)))))
  :hints (("Goal"
    :use ((:instance s14-aligned-age-two-source-supplies-the-fitted-address-cursor (pins (list 1 rx)))
          s14-each-released-issue-selects-the-actual-write-port-address
          s14-all-reached-age-two-issue-addresses-match-the-retained-original-destination
          (:instance s14-pc-103-selected-lane-has-the-singleton-best-key
            (view (m5d-vg-cursor-view prior)) (pre (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-store-original-port (:e s14-effect-store-site)
          (:e nth) (:e equal) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
