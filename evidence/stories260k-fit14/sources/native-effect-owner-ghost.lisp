(in-package "SV")
(include-book "native-effect-launch-owner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-slow-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-original-clear-clock (s)
 (and (not (acl2::tp-get :tx s)) (s14-effect-m1-clear-p (s14-m1-received-frame s))))
(defund s14-effect-original-launch-clock (s)
 (and (not (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
      (s14-effect-m1-admit-step-p (s14-m1-received-frame s) (acl2::tp-get :tape s))))
(local (defthmd s14-effect-launch-excludes-clear
 (implies (s14-effect-original-launch-clock s) (not (s14-effect-original-clear-clock s)))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-original-launch-clock s14-effect-original-clear-clock
          s14-effect-m1-admit-step-p s14-effect-m1-clear-p) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-effect-parked-observer-allocates-or-releases-only-the-original-command-owner
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      ((mv & next) (s14-physical-record pre post edge ghost)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
                (s14-native-non-exp-cursor-status-state-known prior) (s14-effect-m1-parked-domain s))
    (equal next (cond ((s14-effect-original-clear-clock s) nil)
                      ((s14-effect-original-launch-clock s) (list edge nil))
                      (t (list (car ghost) (append (if (equal (s14-control-sample :age pre) 0) nil (cadr ghost)) nil)))))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s))
    :use (s14-effect-physical-edge-clears-appends-or-remains-quiet-on-the-actual-received-command
       s14-effect-five-old-fields-determine-m1-packet-length-and-busy s14-effect-physical-parked-domain-is-exactly-m1-idle-or-an-accepted-clear
       s14-effect-real-service-busy-rises-exactly-on-original-m1-step
       (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1)))
   :in-theory (union-theories '(s14-effect-original-clear-clock s14-effect-original-launch-clock s14-effect-m1-parked-domain
       s14-effect-parked-clear (:e s14-effect-m1-clear-p) (:e bitp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-effect-m1-step-owner-from-the-native-rising-clock-has-no-prior-fetch-and-is-at-age-zero
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      ((mv rec next-ghost) (s14-physical-record pre post edge ghost))
      ((mv next effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
                (s14-native-non-exp-cursor-status-state-known prior) (s14-effect-original-launch-clock s))
    (and (equal next-ghost (list edge nil)) (equal (acl2::tp-get :owner next) (car next-ghost))
         (equal (acl2::tp-get :index next) 0) (equal (acl2::tp-get :age next) 0)
         (equal (cadr rec) nil) (equal effects nil) (equal commit nil))))
 :hints (("Goal" :use (s14-effect-launch-excludes-clear
          s14-effect-parked-observer-allocates-or-releases-only-the-original-command-owner
          (:instance s14-effect-actual-fitted-clock-matches-original-v2-effects-and-commit-on-reset-clear-idle-append-and-launch
              (pins (list 1 rx)))
          (:instance s14-effect-numerical-cursor-state-knows-the-old-slow-issue-bits (rst 1))
          (:instance s14-effect-original-reference-cycle-at-idle-clear-append-or-launch (pins (list 1 rx))))
    :in-theory (union-theories '(s14-effect-original-launch-clock s14-effect-original-clear-clock s14-effect-m1-parked-domain
         s14-effect-m1-admit-step-p s14-effect-m1-parked-effects s14-effect-m1-clear-p s14-effect-m1-good-append-p
         s14-public-native-pre s14-public-native-post mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e bitp) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
