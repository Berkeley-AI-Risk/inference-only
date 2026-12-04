; Join the ordinary and K/V physical STORE addresses on a sampled write clock.
(in-package "SV")

(include-book "native-joint-kv-store-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-store-width" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-store-record-site-number-is-in-the-observer-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-store-record-site-number-is-in-the-reversed-observer-range
   (implies (and (natp pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-store-record-site-number-is-in-the-observer-range (n 104)))
     :in-theory (disable s14-native-enable-site-range (s14-native-enable-site-range) member-equal)
     :do-not-induct t))))

(local
 (defthmd s14-store-cache-site-member-cut
   (iff (member-equal pc '(38 39)) (or (equal pc 38) (equal pc 39)))
   :hints (("Goal" :in-theory (enable member-equal)))))

(local
 (defthmd s14-store-positive-age-uses-the-retained-transaction
   (implies (posp (acl2::tp-get :age ref))
     (equal (s14-scratch-original-txn rom ref) (acl2::tp-get :txn ref)))
   :hints (("Goal" :in-theory (enable s14-scratch-original-txn)))))

(defthmd s14-every-selected-store-destination-is-the-literal-original-key
  (b* ((rx (cadr pins))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (posp (acl2::tp-get :age ref))
                  (implies (member-equal pc '(38 39))
                    (equal (nth 3 view) 7)))
      (equal (s14-lane-address lane t (s14-public-native-pre prior 1 rx))
             (nth 2 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :cases ((equal (nth 2 (m5d-vg-cursor-view prior)) 38)
            (equal (nth 2 (m5d-vg-cursor-view prior)) 39))
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-selected-ordinary-store-lane-address-is-the-retained-original-key
          s14-selected-cache-store-lane-address-is-the-retained-original-key
          (:instance s14-every-selected-store-width-is-the-original-destination-bank-width (rx (cadr pins)))
          s14-store-positive-age-uses-the-retained-transaction
          (:instance s14-store-record-site-number-is-in-the-reversed-observer-range
            (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
           s14-store-cache-site-member-cut m5d-rkv-store-event
           (:e member-equal) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
