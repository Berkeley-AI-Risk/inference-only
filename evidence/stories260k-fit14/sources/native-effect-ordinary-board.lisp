(in-package "SV")
(include-book "native-effect-ordinary-strobes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-outside-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-owner-ghost" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-interior" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-ordinary-inputs-determine-the-busy-and-permit-pins
 (b* ((pre (s14-public-native-pre prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
               (acl2::tp-get :plan s) (not (acl2::tp-get :tx s)) (not (s14-effect-m1-clear-p (s14-m1-received-frame s))))
       (and (equal (svex-env-lookup "chip/service/busy_Z" pre) 1)
            (equal (s14-control-sample :busy pre) 1) (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1))))
 :hints (("Goal" :use (s14-effect-five-old-fields-determine-m1-packet-length-and-busy
      s14-effect-actual-released-contacts-follow-fitted-reply-classification
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append (rst 1))
      (:instance s14-effect-real-service-busy-port-is-the-original-modes-bit (base (s14-public-native-base 1 rx prior)))
      (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/busy_Z") (rst 1))
      (:instance s14-effect-actual-before-after-environments (rst 1))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/busy_Z") (name :busy) (snapshot (s14-public-native-pre prior 1 rx)))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/service_rst_n") (name :rst) (snapshot (s14-public-native-pre prior 1 rx)))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/n216_7") (name :permit) (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-effect-native-old-busy-pair s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
           s14-fitted-owner-inputs-known (:e s14-machine-tables) (:e s14-physical-reply-metadata-sources)
           (:e svex-lookup) (:e car) (:e cdr) (:e assoc-equal) (:e stringp) (:e bitp) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-ordinary-age-is-between-storage-and-outside-issue
 (implies (s14-effect-m1-interior-age-p age) (and (s14-effect-between-memory-ages age) (not (eql age 2)) (not (eql age 0))))
 :hints (("Goal" :in-theory (enable s14-effect-between-memory-ages s14-effect-m1-interior-age-p member-equal)))))
(defthmd s14-effect-sampled-ordinary-interior-clock-is-quiet-and-preserves-all-owned-fetches
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      ((mv rec next) (s14-physical-record pre post edge ghost)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
         (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
         (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
         (s14-effect-m1-interior-age-p (s14-control-sample :age pre)))
   (and (equal (cadr rec) nil) (equal next (list (car ghost) (append (cadr ghost) nil))))))
 :hints (("Goal" :use (s14-ordinary-inputs-determine-the-busy-and-permit-pins
        (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
        (:instance s14-effect-real-busy-interior-slot-has-no-done-no-memory-reads-and-no-writes (rst 1))
        (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1))
        (:instance s14-away-physically-inhibits-every-issue-and-terminal-alias (rst 1))
        (:instance s14-ordinary-age-is-between-storage-and-outside-issue (age (s14-control-sample :age (s14-public-native-pre prior 1 rx))))
        (:instance s14-effect-quiescent-owner-record-is-only-clear-or-the-physical-tape-write
           (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-effect-outside-issue-p s14-effect-between-port-clocks s14-effect-physical-issue-off
        s14-effect-old-slow-controls-known (:e ash) (:e bitp) (:e binary-append))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
