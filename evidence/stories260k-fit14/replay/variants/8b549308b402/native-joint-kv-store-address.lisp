; The selected V2 cache STORE address follows the original live transaction.
(in-package "SV")

(include-book "native-kv-store-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-store-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-kv-store-age-uses-the-original-retained-transaction
   (implies (and (acl2::m5d-engine-valid rom ref) (equal (acl2::tp-get :age ref) 7))
     (equal (acl2::m5d-inflight rom ref) (acl2::tp-get :txn ref)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-engine-valid acl2::nfix-when-natp
           (:e nfix) (:e zp) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-store-cursor-selects-the-original-cache-destination
   (implies (and (acl2::m5d-live-coordinate-p pc 7 i j k ell pos limit)
                 (or (equal pc 38) (equal pc 39)))
     (and (m5d-rkv-index-p ell pos i)
          (equal (nth 2 (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
                 (list (if (equal pc 39) :vc :kc) ell pos i))))
   :hints (("Goal"
     :cases ((equal pc 38))
     :use ((:instance acl2::m5d-kv-cursor-uses-exact-store-and-read-sites
              (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
           (:instance acl2::m5d-cache-copy-is-the-current-actual-source-transaction
              (acl2::pc pc) (acl2::age 7) (acl2::i i) (acl2::j j) (acl2::k k)
              (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
              (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
           (:instance acl2::m5d-actual-m1-cache-copy-value-and-destination
              (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom rom)
              (acl2::tape tape) (acl2::lane i) (acl2::valuep (equal pc 39))))
     :in-theory (e/d (m5d-rkv-index-p acl2::m5d-live-coordinate-p
                      acl2::m5d-hardware-coordinate-p acl2::m5d-kv-source-row)
                     (acl2::m5d-body-width acl2::m5d-source-block acl2::m5d-within-block
                      acl2::m5d-cache-phase acl2::m5d-cursor-transaction
                      acl2::m5d-source-kv-copy acl2::tp-read))
     :do-not-induct t))))

(local
 (defthmd s14-kv-store-literal-sites-select-their-actual-cache-observer-row
   (let ((pc (nth 2 view)) (ell (nth 7 view)))
     (implies (and (or (equal pc 38) (equal pc 39)) (natp ell) (< ell 5))
       (equal (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)
              (s14-kv-store-observer-row (equal pc 39) (m5d-rkv-bank ell)))))
   :hints (("Goal"
     :cases ((equal pc 38) (equal (nth 7 view) 4))
     :in-theory (union-theories '(s14-store-original-port s14-kv-store-observer-row
           m5d-rkv-bank natp (:e s14-effect-store-site) (:e nth)
           (:e binary-+) (:e <) (:e nfix) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-selected-cache-store-lane-address-is-the-retained-original-key
  (b* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (m5d-rkv-store-event pc (nth 3 view)))
      (equal (s14-lane-address lane t (s14-public-native-pre prior 1 rx))
             (nth 2 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 38)
            (equal (nth 7 (m5d-vg-cursor-view prior)) 4))
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-kv-store-age-uses-the-original-retained-transaction
          (:instance s14-kv-store-literal-sites-select-their-actual-cache-observer-row
            (view (m5d-vg-cursor-view prior)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-kv-store-cursor-selects-the-original-cache-destination
            (pc (nth 2 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance m5d-physical-kv-write-selects-the-scheduled-row
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))) (rx (cadr pins))
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age 7)
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-fit14-kv-store-row-decodes-to-its-original-coordinate
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
            (i (nth 4 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))))
          (:instance s14-kv-store-observer-address-decodes-the-real-known-write-bus
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p
          m5d-canonical-running s14-joint-service-sample-ready m5ds-running-storage-and-health
          m5d-rkv-healthy-clock m5d-rkv-all-write-ports-typed m5d-kv-write-selected
          m5d-rkv-index-p m5d-rkv-bank m5d-rkv-store-event acl2::unicity-of-0
          (:e binary-+) (:e zp) (:e bitp) (:e booleanp) (:e nfix) (:e equal) (:e <)
          unsigned-byte-p integer-range-p natp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
