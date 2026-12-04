; Use the fitted event mask at each FETCH clock to prove inactive lanes are quiet.
(in-package "SV")

(include-book "native-special-fetch-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system
                     :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil))

(defthmd s14-qualified-fetch-phase-reads-the-original-age
  (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
    (equal (nth 3 (m5d-vg-cursor-view prior)) (nfix (acl2::tp-get :age ref))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-fetch-source-cursor-p
          (:e nfix) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-qualified-fetch-has-a-numeric-fitted-event-mask
  (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
    (natp (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                                        (s14-public-native-pre prior 1 rx))))
  :hints (("Goal"
    :use ((:instance s14-event-original-running-service-establishes-the-actual-public-controls (s ref))
          (:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
          (:instance s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                             (nfix (acl2::tp-get :age ref)) prior rx)))
          (:instance s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                             (nfix (acl2::tp-get :age ref)) prior rx))
            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-fetch-site-layer
          s14-fetch-pinned-site-p s14-fetch-table-coverage-p
          (:e equal) (:e nth) (:e natp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-known-mask-types-each-lane-read-strobe
   (implies (and (natp idx) (< idx (len lanes))
                 (natp (s14-sampled-storage-strobes lanes pre)))
     (bitp (s14-probe-bit (nth 2 (nth idx lanes)) pre)))
   :hints (("Goal"
     :induct (nth idx lanes)
     :in-theory (e/d (s14-sampled-storage-strobes nth natp)
                    (s14-probe-bit logapp))))))

(defthmd s14-qualified-fetch-disables-the-real-read-of-an-inactive-lane
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref)))
         (lane (nth idx acl2::*s14-native-event-lanes*))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (natp idx) (< idx (len acl2::*s14-native-event-lanes*)) (consp lane)
                  (not (member-equal (car lane) (s14-operand-fetch-banks-at-age pc age))))
      (equal (s14-probe-bit (nth 2 lane) pre) 0)))
  :hints (("Goal"
    :use (s14-qualified-fetch-has-a-numeric-fitted-event-mask
          (:instance s14-special-known-mask-types-each-lane-read-strobe
            (lanes acl2::*s14-native-event-lanes*) (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-qualified-fetch-saves-the-exact-active-lane-index-and-data (lane-index idx))
          (:instance s14-qualified-fetch-has-no-ordered-row-for-an-inactive-bank
            (bank (car (nth idx acl2::*s14-native-event-lanes*)))))
    :in-theory (union-theories '(bitp (:e equal) (:e assoc-equal) (:e len) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-two-qualified-fetches-share-the-intake-entry-pc-and-literal-ages
  (let ((middle (s14-public-native-high prior 1 rx0)))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref0)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1))
      (and (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
           (equal (nth 2 (m5d-vg-cursor-view middle)) pc)
           (equal (nfix (acl2::tp-get :age ref0)) 0)
           (equal (nfix (acl2::tp-get :age ref1)) 1))))
  :hints (("Goal"
    :use (s14-intake-legal-released-prefix-reaches-the-actual-issue-view
          (:instance s14-qualified-fetch-phase-reads-the-original-age (rx rx0) (ref ref0))
          (:instance s14-qualified-fetch-phase-reads-the-original-age
            (prior (s14-public-native-high prior 1 rx0)) (rx rx1) (ref ref1)))
    :in-theory (union-theories '(s14-intake-prefix-p nth (:e nth) (:e zp) (:e binary-+)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
