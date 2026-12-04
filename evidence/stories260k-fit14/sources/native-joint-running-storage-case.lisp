; The actual running cursor selects a fetch, a write, or an inactive
; scratch clock. Observed age and busy use the same original cursor.
(in-package "SV")

(include-book "native-joint-scratch-quiet" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-original-running-clock-has-fitted-busy-and-age
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (svex-env-lookup "chip/service/busy_Z" pre) 1)
           (equal (s14-control-sample :age pre) (nth 3 view)))))
  :hints (("Goal"
    :use (s14-joint-uart-and-storage-supply-the-original-physical-effect-owner
          s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-effect-five-old-fields-determine-m1-packet-length-and-busy
            (s ref) (rx (cadr pins)))
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins)))
          (:instance s14-effect-real-service-busy-port-is-the-original-modes-bit
            (base (s14-public-native-base 1 (cadr pins) prior)))
          (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
            (wire "chip/service/busy_Z") (rst 1) (rx (cadr pins)))
          (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field
            (key :age) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-native-legal-control-statep
         s14-joint-service-agrees acl2::m5d-live-coordinate-p
         s14-effect-native-old-busy-pair s14-fitted-metadata-env
         s14-fitted-owner-inputs-known s14-snapshot-classify-strobes (:type-prescription nfix)
         svex-env-lookup-of-svex-alist-eval (:e s14-effect-coordinate-index) (:e strip-cars)
         (:e member-equal) (:e s14-machine-tables) (:e s14-physical-reply-metadata-sources)
         (:e svex-lookup) (:e car) (:e cdr) (:e equal) (:e bitp)
         car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-reference-pc-bound-is-in-the-checked-site-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal"
     :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-checked-program-enumerates-every-legal-original-site
   (implies (and (natp pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-reference-pc-bound-is-in-the-checked-site-range (n 104)))
     :in-theory (disable s14-native-enable-site-range (s14-native-enable-site-range) member-equal)
     :do-not-induct t))))

(local
 (defthmd s14-writeback-age-and-the-alternate-age-are-seven-or-127
   (let ((last (car (s14-effect-store-site pc))))
     (and (or (equal last 7) (equal last 127))
          (equal (s14-offslot-age pc) (if (equal last 127) 7 127))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-store-site s14-offslot-age
          car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))))))

(defthmd s14-aligned-fetch-is-not-an-original-writeback-clock
  (let* ((view (m5d-vg-cursor-view prior)) (age (nth 3 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 0) (equal age 1)))
      (not (s14-scratch-original-write-clock rom ref))))
  :hints (("Goal"
    :use (s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
          (:instance s14-writeback-age-and-the-alternate-age-are-seven-or-127
            (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (not (member-equal age '(0 1)))
                  (not (s14-scratch-original-write-clock rom ref)))
      (or (s14-effect-between-port-clocks prior 1 rx)
          (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
               (s14-offslot-cursor-p pc view)))))
  :hints (("Goal"
    :use (s14-aligned-original-running-clock-has-fitted-busy-and-age
          s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
          (:instance s14-writeback-age-and-the-alternate-age-are-seven-or-127
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-checked-program-enumerates-every-legal-original-site
            (pc (nth 2 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
         s14-effect-between-port-clocks s14-effect-between-memory-ages
         s14-offslot-cursor-p s14-fetch-source-cursor-p acl2::nfix-when-natp
         member-equal (:e member-equal) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
