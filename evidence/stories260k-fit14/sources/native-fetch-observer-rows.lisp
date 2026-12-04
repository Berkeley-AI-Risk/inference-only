(in-package "SV")

(include-book "native-effect-m1-selected-fetch" :dir :fit14-fetch-effects
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The row and its address and word all come from the same literal observer clock.
(defund s14-fetch-observer-table-rows (pc age prior rx)
  (s14-effect-sample-port-locations
    (s14-fetch-table-ports (s14-fetch-determined-site pc age prior rx)
                           (s14-fetch-site-layer (m5d-vg-cursor-view prior)))
    nil (s14-public-native-pre prior 1 rx) (s14-public-native-post prior 1 rx)))

(local
 (defthmd s14-fetch-observer-pinned-site-is-checked
   (implies (s14-fetch-pinned-site-p site prior rx)
            (member-equal site *s14-effect-fetch-sites*))
   :hints (("Goal" :in-theory (union-theories '(s14-fetch-pinned-site-p)
                                                  (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-observer-layer-is-checked
   (or (equal (s14-fetch-site-layer view) 4)
       (equal (s14-fetch-site-layer view) 0))
   :hints (("Goal" :in-theory (enable s14-fetch-site-layer)))))

(defthmd s14-fetch-observer-qualified-phases-sample-the-checked-rows
  (b* ((age (nfix (acl2::tp-get :age ref)))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (site (s14-fetch-determined-site pc age prior rx))
       (rows (s14-effect-real-fetch-rows pre post)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-effect-old-service-fields-agree prior ref)
                  (acl2::tp-get :plan ref) (not (acl2::tp-get :tx ref))
                  (not (s14-effect-m1-clear-p (s14-m1-received-frame ref)))
                  (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
                  (s14-fetch-source-cursor-p pc age (m5d-vg-cursor-view prior))
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
             (and (equal (s14-control-sample :permit pre) 1)
                  (equal (s14-control-sample :pc pre) pc)
                  (equal (s14-control-sample :age pre) age)
                  (equal (s14-fetch-table-roles site) (cadr (nth pc *s14-native-observer-roles*)))
                  (equal rows (s14-fetch-observer-table-rows pc age prior rx))
                  (no-duplicatesp-equal (strip-cars rows))
                  (not (s14-unclaimed-read-rows (s14-fetch-table-roles site) rows))
                  (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post)))))
  :hints (("Goal"
           :use ((:instance s14-event-original-running-service-establishes-the-actual-public-controls (s ref))
                 (:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
                            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
                 (:instance s14-fetch-observer-pinned-site-is-checked
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                                           (nfix (acl2::tp-get :age ref)) prior rx)))
                 (:instance s14-fetch-site-index-identifies-the-original-physical-decoder-and-two-fetch-clocks
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                                           (nfix (acl2::tp-get :age ref)) prior rx)))
                 (:instance s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                                           (nfix (acl2::tp-get :age ref)) prior rx)))
                 (:instance s14-fetch-observer-layer-is-checked (view (m5d-vg-cursor-view prior)))
                 (:instance s14-fetch-all-real-source-rows-are-covered-and-share-exactly-the-required-banks
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                                           (nfix (acl2::tp-get :age ref)) prior rx))
                            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))
                            (pre (s14-public-native-pre prior 1 rx))
                            (post (s14-public-native-post prior 1 rx))))
           :in-theory (union-theories '(s14-fetch-observer-table-rows s14-fetch-table-roles
                                        s14-fetch-determined-site nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
