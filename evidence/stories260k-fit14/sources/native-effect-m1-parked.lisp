(in-package "SV")
(include-book "native-effect-append-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-owner-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-m1-parked-domain (s)
 (or (not (acl2::tp-get :plan s)) (and (not (acl2::tp-get :tx s)) (s14-effect-m1-clear-p (s14-m1-received-frame s)))))
(local (defthmd s14-effect-no-packet-is-neither-clear-nor-write
  (and (not (s14-effect-m1-clear-p nil)) (not (s14-effect-m1-good-append-p nil length)))
  :hints (("Goal" :in-theory (union-theories '(s14-effect-m1-good-append-p s14-effect-m1-clear-p (:e acl2::tp-token)
       (:e acl2::tp-kind)) (theory 'minimal-theory))))))
(local (defthmd s14-effect-clear-and-append-are-disjoint
 (implies (s14-effect-m1-clear-p f) (not (s14-effect-m1-good-append-p f length)))
 :hints (("Goal" :in-theory (enable s14-effect-m1-clear-p s14-effect-m1-good-append-p)))))
(local (defthmd s14-effect-physical-clock-uses-the-original-m1-command-and-value
 (b* ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      (tape (acl2::tp-get :tape s)) (frame (s14-m1-received-frame s)) (tx (acl2::tp-get :tx s))
      ((mv rec &) (s14-physical-record pre post edge ghost)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
                (s14-effect-old-slow-controls-known prior 1 rx) (s14-effect-m1-parked-domain s))
    (equal (cadr rec) (and (not tx) (s14-effect-m1-parked-effects frame edge tape)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (acl2::tp-get :plan s)
      (s14-effect-m1-clear-p (s14-m1-received-frame s)) (s14-effect-m1-good-append-p (s14-m1-received-frame s) (len (acl2::tp-get :tape s))))
    :use (s14-effect-physical-edge-clears-appends-or-remains-quiet-on-the-actual-received-command
          s14-effect-physical-tape-event-names-m1-address-and-token-on-every-accepted-append
          s14-effect-five-old-fields-determine-m1-packet-length-and-busy
          s14-effect-physical-parked-domain-is-exactly-m1-idle-or-an-accepted-clear
          (:instance s14-effect-clear-and-append-are-disjoint (f (s14-m1-received-frame s)) (length (len (acl2::tp-get :tape s)))))
    :in-theory (union-theories '(s14-effect-good-parked-append s14-effect-parked-clear s14-effect-m1-parked-domain
       s14-effect-m1-parked-effects s14-effect-no-packet-is-neither-clear-nor-write binary-append endp (:e binary-append)
       (:e endp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-effect-original-command-list-satisfies-v2-exactly
 (acl2::tp-v2-effects-okp (and accept (s14-effect-m1-parked-effects frame edge tape))
                          (and accept (s14-effect-m1-parked-effects frame edge tape)))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-m1-parked-effects acl2::tp-v2-effects-okp
    acl2::tp-v2-read-batch-p (:e acl2::tp-v2-match-reads) (:e car) (:e cdr) (:e consp) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-effect-actual-fitted-clock-matches-original-v2-effects-and-commit-on-reset-clear-idle-append-and-launch
 (b* (((mv & pre post) (s14-native-observed-rise prior pins))
      (rec (mv-nth 0 (s14-physical-record pre post edge ghost)))
      ((mv & effects commit) (acl2::tp-cycle pins edge rom s)))
  (implies (and (bitp (car pins)) (bitp (cadr pins))
        (implies (eql (car pins) 1)
            (and (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
                 (s14-effect-old-slow-controls-known prior 1 (cadr pins)) (s14-effect-m1-parked-domain s))))
     (and (equal (cadr rec) effects) (acl2::tp-v2-effects-okp effects (cadr rec)) (equal commit nil))))
 :hints (("Goal" :cases ((eql (car pins) 0)) :use (s14-any-asserted-reset-agrees-with-the-original-m1-effect-and-commit
    s14-uart-projection-uses-only-the-two-sampled-input-pins
    (:instance s14-uart-projection-uses-only-the-two-sampled-input-pins (sample pins))
    s14-effect-original-reference-cycle-at-idle-clear-append-or-launch
    (:instance s14-effect-physical-clock-uses-the-original-m1-command-and-value (rx (cadr pins)))
    (:instance s14-effect-original-command-list-satisfies-v2-exactly (accept (not (acl2::tp-get :tx s)))
       (tape (acl2::tp-get :tape s)) (frame (s14-m1-received-frame s))))
    :in-theory (union-theories '(s14-effect-m1-parked-domain s14-public-native-pre s14-public-native-post
        bitp mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
