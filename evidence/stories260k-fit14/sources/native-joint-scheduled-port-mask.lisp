; Recover the measured fetch and ordinary write masks at a reached service
; clock, using the original cursor and just the binary sample controls.
(in-package "SV")

(include-book "native-joint-store-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-total" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-running-fetch-clock-has-the-original-instruction-mask
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (age (nth 3 view))
         (site (s14-fetch-determined-site pc age prior rx))
         (layer (s14-fetch-site-layer view))
         (sample (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                    (s14-public-native-pre prior 1 rx))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (bitp rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
      (and (member-equal site *s14-effect-fetch-sites*)
           (equal (car site) (nth 0 (s14-scratch-board-coordinate prior rx)))
           (or (equal layer 0) (equal layer 4))
           (equal sample (s14-fetch-table-mask site layer)))))
  :hints (("Goal"
    :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-original-running-clock-has-released-physical-permit
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins)))
          (:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (rx (cadr pins)))
          (:instance s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                      (nth 3 (m5d-vg-cursor-view prior)) prior (cadr pins)))
            (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
         s14-fetch-site-layer s14-fetch-pinned-site-p s14-fetch-determined-site
         car-cons cdr-cons nth (:e zp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-store-original-pc-in-checked-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal"
     :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-store-checked-ascending-program-includes-each-legal-pc
   (implies (and (natp pc) (< pc 104))
     (member-equal pc (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-store-original-pc-in-checked-range (n 104)))
     :in-theory (disable s14-native-enable-site-range
                  (s14-native-enable-site-range) member-equal)
     :do-not-induct t))))

(defthmd s14-aligned-running-write-clock-has-the-original-instruction-mask
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (sample (s14-sampled-storage-strobes acl2::*s14-native-event-lanes*
                     (s14-public-native-pre prior 1 rx))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run) (bitp rx)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view)))
      (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
           (equal pc (nth 0 (s14-scratch-board-coordinate prior rx)))
           (equal sample
                  (s14-effect-store-one-hot
                    (nth (if (equal (nth 7 view) 4) 2 1) (s14-effect-store-site pc)))))))
  :hints (("Goal"
    :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
          s14-aligned-nonterminal-running-clock-has-the-physical-store-controls
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins)))
          (:instance s14-store-checked-ascending-program-includes-each-legal-pc
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-store-actual-94-strobe-sample-selects-only-the-original-write-bank-at-all-sites
            (pc (nth 2 (m5d-vg-cursor-view prior))) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
                  s14-store-original-port car-cons cdr-cons nth (:e zp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
