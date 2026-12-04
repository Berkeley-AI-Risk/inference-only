(in-package "SV")
(include-book "native-effect-fetch-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-coverage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-fetch-site-layer (view) (if (equal (nth 7 view) 4) 4 0))
(defund s14-fetch-pinned-site-p (site prior rx)
 (let ((pc (nth 0 site)) (age (nth 1 site)) (idx (nth 2 site)))
   (and (member-equal site *s14-effect-fetch-sites*)
        (s14-fetch-source-cursor-p pc age (m5d-vg-cursor-view prior))
        (equal (s14-fetch-bank-at-board-cut pc age (s14-public-native-base 1 rx prior)) (nfix idx)))))
(defthmd s14-fetch-site-index-identifies-the-original-physical-decoder-and-two-fetch-clocks
 (let ((pc (nth 0 site)) (age (nth 1 site)) (pre (s14-public-native-pre prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-fetch-pinned-site-p site prior rx))
      (and (equal (s14-control-sample :age pre) age) (or (equal age 0) (equal age 1))
           (equal (s14-control-sample :pc pre) pc) (not (s14-event-cursor-can-complete (m5d-vg-cursor-view prior)))
           (equal (s14-fetch-table-roles site) (s14-effect-real-fetch-roles pre)))))
 :hints (("Goal" :use ((:instance s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
                   (layer 0))
       (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :age))
       (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :pc))
       (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1)))
   :in-theory (union-theories '(s14-fetch-table-coverage-p s14-fetch-pinned-site-p s14-fetch-source-cursor-p
      s14-event-cursor-can-complete s14-effect-real-fetch-roles s14-fetch-table-roles s14-snapshot-classify-strobes
      nfix (:e natp) natp (:e strip-cars) (:e member-equal) (:e s14-effect-coordinate-index) (:e bitp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
 (let ((pre (s14-public-native-pre prior 1 rx)) (view (m5d-vg-cursor-view prior)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
         (s14-fetch-pinned-site-p site prior rx) (equal (svex-env-lookup "chip/service/n216_7" pre) 1))
      (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) (s14-fetch-table-mask site (s14-fetch-site-layer view)))))
 :hints (("Goal" :use (s14-fetch-all-ninety-four-observed-read-and-write-strobes-follow-the-original-fetch-phase)
  :in-theory (union-theories '(s14-fetch-pinned-site-p s14-fetch-table-mask s14-fetch-reached-site-mask s14-fetch-site-layer)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-fetch-resting-five-engines
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
             (s14-fetch-pinned-site-p site prior rx))
   (s14-effect-physical-issue-off (s14-public-native-pre prior 1 rx) (s14-public-native-post prior 1 rx)))
 :hints (("Goal" :use (s14-fetch-site-index-identifies-the-original-physical-decoder-and-two-fetch-clocks
      (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1))
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-away-physically-inhibits-every-issue-and-terminal-alias (rst 1)))
    :in-theory (union-theories '(s14-effect-outside-issue-p s14-effect-physical-issue-off s14-effect-old-slow-controls-known (:e bitp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-fetch-catalog-layer-is-physical-low-or-high
 (or (equal (s14-fetch-site-layer view) 4) (equal (s14-fetch-site-layer view) 0))
 :hints (("Goal" :in-theory (enable s14-fetch-site-layer)))))
(local (defthmd s14-fetch-site-at-the-raw-pins-is-in-the-checked-list
 (implies (s14-fetch-pinned-site-p site prior rx) (member-equal site *s14-effect-fetch-sites*))
 :hints (("Goal" :in-theory (union-theories '(s14-fetch-pinned-site-p) (theory 'minimal-theory))))))
(local (defthmd s14-fetch-physical-rows-on-the-pinned-site
 (let* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
        (view (m5d-vg-cursor-view prior)) (rows (s14-effect-real-fetch-rows pre post)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
             (s14-fetch-pinned-site-p site prior rx) (equal (svex-env-lookup "chip/service/n216_7" pre) 1))
   (and (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post))
        (equal rows (s14-effect-sample-port-locations (s14-fetch-table-ports site (s14-fetch-site-layer view)) nil pre post))
        (no-duplicatesp-equal (strip-cars rows)) (no-duplicatesp-equal (s14-lane-events :read owner rows))
        (not (s14-unclaimed-read-rows (s14-fetch-table-roles site) rows)))))
 :hints (("Goal" :use (s14-fetch-site-at-the-raw-pins-is-in-the-checked-list
        s14-fetch-native-sample-names-the-static-mask-at-the-reached-pc-bank-and-layer
        (:instance s14-fetch-catalog-layer-is-physical-low-or-high (view (m5d-vg-cursor-view prior)))
        (:instance s14-fetch-all-real-source-rows-are-covered-and-share-exactly-the-required-banks
         (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))
         (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-fetch-every-original-addressed-phase-reports-only-its-ordered-real-reads-and-captures-their-addresses
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      ((mv rec next) (s14-physical-record pre post edge ghost)) (age (nth 1 site)) (owner (car ghost))
      (selected (s14-fetch-table-ports site (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
      (rows (s14-effect-sample-port-locations selected nil pre post)) (roles (s14-fetch-table-roles site))
      (ordered (s14-order-physical-reads roles rows)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
       (not (s14-effect-m1-clear-p (s14-m1-received-frame s))) (s14-fetch-pinned-site-p site prior rx))
    (and (equal (cadr rec) (s14-lane-events :read owner ordered))
         (acl2::tp-v2-effects-okp (s14-read-operand-events roles rows owner) (cadr rec))
         (equal next (list owner (append (if (equal age 0) nil (cadr ghost)) (s14-address-history ordered)))))))
 :hints (("Goal" :use
   (s14-fetch-site-index-identifies-the-original-physical-decoder-and-two-fetch-clocks
    s14-event-original-running-service-establishes-the-actual-public-controls
    s14-event-observer-sees-no-early-completion-away-from-the-last-instruction-and-lane
    s14-fetch-resting-five-engines
    (:instance s14-fetch-physical-rows-on-the-pinned-site (owner (car ghost)))
    (:instance s14-only-clocked-source-reads-determine-the-whole-ordinary-fetch-record
         (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx)))
    (:instance s14-entire-read-record-honors-original-v2-multiplicity-for-every-claimed-fitted-bank
         (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
   :in-theory (union-theories '(s14-effect-real-ordered-fetches mv-nth (:e mv-nth) (:e zp)
           (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
