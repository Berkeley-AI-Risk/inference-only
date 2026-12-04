(in-package "SV")
(include-book "native-effect-issue-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-issue-classes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-issue-native-m1-site-clock-p (s pc prior rx)
 (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
       (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
       (member-equal pc (reverse (s14-native-enable-site-range 104)))
       (s14-phase-issue-cursor-p pc (m5d-vg-cursor-view prior)) (s14-phase-slow-ready-p pc prior rx)))
(local (defthmd s14-issue-original-active-service-establishes-full-clock
 (implies (s14-issue-native-m1-site-clock-p s pc prior rx)
   (s14-phase-issue-clock-p pc prior rx))
 :hints (("Goal" :use s14-event-original-running-service-establishes-the-actual-public-controls
    :in-theory (union-theories '(s14-issue-native-m1-site-clock-p s14-phase-issue-clock-p)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-issue-site-selects-the-certified-pc-age-and-public-contacts
 (let ((pre (s14-public-native-pre prior 1 rx)))
  (implies (s14-issue-native-m1-site-clock-p s pc prior rx)
   (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (equal (s14-control-sample :age pre) 2)
        (equal (s14-control-sample :pc pre) pc) (equal (s14-control-sample :busy pre) 1)
        (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
        (equal (svex-env-lookup "chip/service/busy_Z" pre) 1))))
 :hints (("Goal" :use (s14-event-original-running-service-establishes-the-actual-public-controls
        s14-issue-all-fitted-registered-operation-decodes-agree-with-the-original-104-instructions
        (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :age))
        (:instance s14-effect-every-released-event-coordinate-is-its-original-prior-native-cursor-field (key :pc))
        (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1)))
    :in-theory (union-theories '(s14-issue-native-m1-site-clock-p s14-phase-issue-cursor-p s14-snapshot-classify-strobes
           (:e s14-effect-coordinate-index) (:e strip-cars) (:e member-equal) nfix natp (:e natp) (:e bitp))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-issue-real-clock-has-no-storage-read-write-or-completion
 (let ((pre (s14-public-native-pre prior 1 rx)))
  (implies (s14-issue-native-m1-site-clock-p s pc prior rx)
     (and (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) 0) (equal (s14-control-sample :done pre) 0))))
 :hints (("Goal" :use (s14-issue-site-selects-the-certified-pc-age-and-public-contacts
        (:instance s14-effect-real-busy-interior-slot-has-no-done-no-memory-reads-and-no-writes (rst 1))
        (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1)))
    :in-theory (union-theories '(s14-issue-native-m1-site-clock-p s14-effect-between-port-clocks s14-effect-between-memory-ages
           (:e member-equal) (:e bitp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-issue-physical-record-at-all-104-ordinary-sites-is-the-live-authenticated-consumer-transaction
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      (class (s14-ordinary-approved-engine pc)) (op (s14-issue-fitted-code pc))
      (args (s14-issue-previous-fetch-arguments pc pre ghost)) (dst (s14-issue-destination-address-from-the-port pc pre))
      ((mv rec gh) (s14-physical-record pre post edge ghost)))
  (implies (s14-issue-native-m1-site-clock-p s pc prior rx)
    (and (equal (cadr rec) (s14-issue-original-board-output class op args dst (car ghost) pre post))
         (equal gh (list (car ghost) (append (cadr ghost) nil))))))
 :hints (("Goal" :use (s14-issue-site-selects-the-certified-pc-age-and-public-contacts
      s14-issue-real-clock-has-no-storage-read-write-or-completion s14-issue-original-active-service-establishes-full-clock
      s14-phase-original-engine-is-the-only-issue-and-all-enable-aliases-agree-at-all-104-sites
      (:instance s14-issue-clock-captures-exactly-one-engine-event-and-diagnoses-each-physical-payload-mismatch
         (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
