; Recover the qualified ISSUE inputs from the two clocks in the joint prefix.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-interval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-running-prefix-provides-the-old-aligned-controls
   (b* (((list prior & & phase ref & & & & & &) prefix))
     (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                   (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
       (and (s14-joint-public-and-storage-alignment rom prior phase ref)
            (acl2::tp-get :plan ref)
            (s14-native-cursor-status-state-known prior)
            (s14-native-exp-latches-binary-p 8 prior))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
              (pins (list 1 rx)) (prior (car prefix)) (phase (cadddr prefix))
              (ref (car (cddddr prefix)))))
     :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
           s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-real-age-two-sample-carries-the-qualified-original-intake
  (b* (((list prior & & & ref & & slot fetch & &) prefix)
       ((list entry entry-ref & first-edge r0 r1) fetch)
       (middle (s14-public-native-high entry 1 r0))
       (middle-ref (acl2::m5ds-next (list 1 r0) first-edge rom entry-ref))
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (equal (acl2::tp-get :age ref) 2))
      (and (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)
           (equal prior (s14-intake-age-two-state entry r0 r1))
           (equal (m5d-vg-cursor-view prior) (list 1 0 pc 2 i j k ell pos limit))
           (s14-checked-fetch-sample-p entry r0 entry-ref)
           (s14-checked-fetch-sample-p middle r1 middle-ref)
           (equal (acl2::tp-get :txn ref) (s14-scratch-original-txn rom entry-ref))
           (equal slot (list entry entry-ref (list r0 r1))))))
  :hints (("Goal"
    :use (s14-v2-running-prefix-provides-the-old-aligned-controls
          (:instance s14-the-live-running-pin-qualifies-the-intake-interval-before-testing-data
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-recorded-entry-cursor-and-two-healthy-fetches-qualify-the-actual-intake
             (prior (car prefix)) (ref (car (cddddr prefix))) (slot (cadddr (cddddr prefix)))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-checked-two-fetch-samples-p
          s14-slot-and-fetch-samples-agree-p s14-checked-fetch-sample-p
          s14-fitted-slot-retains-original-entry-transaction-p
          (:e equal) (:e posp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
