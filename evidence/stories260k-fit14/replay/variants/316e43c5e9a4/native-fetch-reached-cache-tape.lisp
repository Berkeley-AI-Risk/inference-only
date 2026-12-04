; The cache and tape rows come from the initialized old service prefixes.
(in-package "SV")

(include-book "native-fetch-reached-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-observer-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-selected-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-kv-read-width" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-cache-low-is-the-observer-preedge
   (equal (m5d-kv-board-low prior rx) (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-kv-board-low s14-public-native-pre
          s14-native-observed-rise s14-half-clock-has-pair-shape mv-nth (:e mv-nth)
          (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-cache-selected-lane-is-in-the-fitted-catalog
   (implies (bitp bank)
     (member-equal (s14-kv-observer-row v bank) acl2::*s14-native-event-lanes*))
   :hints (("Goal" :cases ((equal bank 0) v)
     :in-theory (enable s14-kv-observer-row bitp)
     :do-not-induct t))))

(local
 (defthmd s14-fetch-cache-layer-selects-a-real-bank
   (bitp (m5d-rkv-bank ell))
   :hints (("Goal" :in-theory (enable m5d-rkv-bank bitp)))))

(local
 (defthmd s14-fetch-transaction-uses-the-inflight-source
   (implies (acl2::m5d-engine-valid rom ref)
     (equal (s14-m1-effective-txn ref rom) (acl2::m5d-inflight rom ref)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-engine-valid acl2::m5d-inflight s14-m1-effective-txn)
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-cache-bank-selection-is-the-single-original-argument
   (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
        (bank (if (equal pc 51) :vc :kc))
        (rom (acl2::stories260k-fixed-rom))
        (args (cadr (acl2::m5d-inflight rom ref))))
     (implies (and (s14-fetch-reference-cursor-aligned-p prior ref)
                   (or (equal pc 43) (equal pc 51)))
       (equal (s14-fetch-history-bank-arguments bank (s14-fetch-history-positions-at-clock prior ref))
              (list (nth 2 args)))))
   :hints (("Goal"
     :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 51))
     :use ((:instance s14-fetch-transaction-uses-the-inflight-source (rom (acl2::stories260k-fixed-rom))))
     :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p s14-fetch-history-positions-at-clock
           s14-fetch-history-positions s14-fetch-history-bank-arguments
           s14-role-name acons nth (:e nth) (:e equal) (:e endp) (:e zp) (:e binary-+)
           (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-selected-cache-operand-supplies-the-fitted-fetch-bank
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (ref (car (acl2::m5d-reference-cache-shadows-through history 1 rom (acl2::tp-reset) nil nil)))
       (view (m5d-vg-cursor-view prior)) (pc (nth 2 view))
       (bank (if (equal pc 51) :vc :kc)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (or (equal pc 43) (equal pc 51)) (equal (nth 3 view) 0)
                  (m5d-rkv-healthy-clock prior rx) (s14-kv-depth-bits-known prior))
      (s14-fetch-history-bank-provider-p bank (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows pc 0 prior rx))))
  :hints (("Goal"
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 51)
            (equal (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 0))
    :use ((:instance s14-at-a-reached-attention-fetch-the-fitted-kv-observer-reads-the-exact-original-value
            (rom (acl2::stories260k-fixed-rom)) (start 1) (pins (list 1 rx)))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                        (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx))
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                        (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance s14-fetch-cache-bank-selection-is-the-single-original-argument
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                        (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance s14-fitted-active-lane-supplies-all-shared-argument-positions
            (lane (s14-kv-observer-row (equal (nth 2 (m5d-vg-cursor-view prior)) 51)
                    (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
            (ref (car (acl2::m5d-reference-cache-shadows-through history 1
                        (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))
          (:instance s14-fetch-cache-selected-lane-is-in-the-fitted-catalog
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 51))
            (bank (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior)))))
          (:instance s14-fetch-cache-layer-selects-a-real-bank (ell (nth 7 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fetch-cache-low-is-the-observer-preedge
          s14-fetch-reference-cursor-aligned-p s14-joint-public-and-storage-alignment
          bitp s14-fetch-history-row-matches-arguments (:e endp) (:e s14-kv-observer-row)
          nth (:e nth) (:e zp) (:e binary-+)
          (:e nfix) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-tape-selects-the-original-pc-zero-argument
   (b* ((view (m5d-vg-cursor-view prior))
        (rom (acl2::stories260k-fixed-rom))
        (tx (acl2::m5d-cursor-transaction
              0 (nth 4 view) (nth 5 view) (nth 6 view) (nth 7 view) (nth 8 view)
              (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
     (implies (and (s14-joint-service-agrees rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run) (equal (nth 2 view) 0)
                   (natp (nth 8 view))
                   (s14-fetch-reference-cursor-aligned-p prior ref))
       (equal (s14-fetch-history-bank-arguments :tape (s14-fetch-history-positions-at-clock prior ref))
              (list (car (cadr tx))))))
   :hints (("Goal"
     :use ((:instance s14-fetch-transaction-uses-the-inflight-source (rom (acl2::stories260k-fixed-rom)))
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (rom (acl2::stories260k-fixed-rom))))
     :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p s14-fetch-history-positions-at-clock
           s14-fetch-history-positions s14-fetch-history-bank-arguments
           s14-role-name acons (:e nth) (:e equal) (:e endp) (:e zp) (:e binary-+)
           nth (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-selected-tape-prefix-supplies-the-pc-zero-fetch-bank
  (b* ((rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)) (pos (nth 8 view))
       (tape (acl2::tp-get :tape ref)))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (equal (nth 2 view) 0) (equal (nth 3 view) 0)
                  (m5d-tap-read-typed prior rx) (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-uncancelled prior rx)
                  (natp pos) (< pos (len tape)) (natp (nth pos tape)))
      (s14-fetch-history-bank-provider-p :tape (s14-fetch-history-positions-at-clock prior ref)
        (s14-fetch-observer-table-rows 0 0 prior rx))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix (bank :x) (probe 0))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fetch-tape-selects-the-original-pc-zero-argument
            (pins (list 1 rx)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-fit14-pc0-observer-carries-the-literal-original-copy-argument
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (rom (acl2::stories260k-fixed-rom))
            (ram (acl2::tp-get :ram (caddr (s14-fetch-storage-prefix :x history powerup))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup))))
            (i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-fitted-active-lane-supplies-all-shared-argument-positions
            (lane (s14-fetch-tape-lane))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-fetch-reference-cursor-aligned-p s14-fetch-history-row-matches-arguments
          s14-fetch-qualified-observer-phase-p nth (:e nth) (:e zp) (:e binary-+)
          (:e car) (:e cdr) (:e s14-fetch-tape-lane) (:e assoc-equal) (:e member-equal) (:e endp)
          (:e natp) (:e nfix) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
