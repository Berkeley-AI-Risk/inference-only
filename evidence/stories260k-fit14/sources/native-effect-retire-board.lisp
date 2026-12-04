(in-package "SV")
(include-book "native-effect-retire-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-retire-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-retire-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-retire-best-write-value (pre) (s14-lane-word (nth 7 acl2::*s14-native-event-lanes*) t pre))
(defthmd s14-retire-fixed-destination-is-the-best-scalar
 (equal (s14-retired-best-event pre owner) (list :write owner '(:best) (s14-retire-best-write-value pre)))
 :hints (("Goal" :in-theory (union-theories '(s14-retired-best-event s14-retire-best-write-value s14-lane-address s14-probe-address
       s14-probe-word (:e endp) (:e s14-probe-word) (:e nth) (:e member-equal) (:e natp) (:e nfix) (:e binary-+) (:e car) (:e cdr))
       (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-retire-original-fitted-clock-writes-best-then-reads-real-winner-and-stores-it
 (b* ((pre (s14-public-native-pre prior rst rx)) (post (s14-public-native-post prior rst rx))
      (env (s14-fitted-metadata-env (s14-public-native-base rst rx prior)))
      (owner (car ghost)) (length (svex-env-lookup "length" env)) (winner (svex-env-lookup "winner" env))
      ((mv rec next) (s14-physical-record pre post edge ghost)))
   (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-native-non-exp-cursor-status-state-known prior) (s14-effect-native-retire-p prior rst rx))
     (and (equal (cadr rec)
           (list (list :write owner '(:best) (s14-retire-best-write-value pre)) (list :read owner '(:winner) winner)
                 (list :write owner (list :tape length) winner)))
          (equal next nil))))
 :hints (("Goal" :use (s14-retire-every-storage-bank-selects-the-two-transfers
       s14-retire-actual-sampled-reset-permit-and-done-bits s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits
       s14-uart-legal-native-state-types-the-request-and-the-command-cut s14-retire-physically-inhibits-every-issue-and-terminal-alias
       (:instance s14-retire-read-and-append-sample-the-same-actual-retained-winner (owner (car ghost)))
       (:instance s14-retire-three-actual-ordered-events-and-owner-release (pre (s14-public-native-pre prior rst rx))
                  (post (s14-public-native-post prior rst rx))))
    :in-theory (union-theories '(s14-effect-physical-issue-off s14-effect-old-slow-controls-known
          s14-retire-observed-events s14-retire-fixed-destination-is-the-best-scalar mv-nth (:e mv-nth)
          (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
