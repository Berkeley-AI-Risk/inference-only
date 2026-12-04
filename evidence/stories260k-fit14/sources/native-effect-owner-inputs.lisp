(in-package "SV")
(include-book "native-effect-decoded-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
; All five fields are old controller/decoder state. No response, done,
; commit, winner, engine input, or observed effect appears in this cut.
(defund s14-effect-old-service-fields-agree (prior s)
 (let ((front (s14-front-view (s14-native-front-view prior))) (mode (s14-fitted-public-mode prior)))
   (and (equal (nth 6 (car front)) (nth 6 (acl2::tp-get :rx s)))
        (equal (cadr front) (acl2::tp-get :partial s))
        (equal (car mode) (if (acl2::tp-get :plan s) 1 0))
        (equal (caddr mode) (len (acl2::tp-get :tape s)))
        (equal (caar (s14-fitted-transmitter-view prior)) (if (acl2::tp-get :tx s) 1 0)))))
(local (defthmd s14-effect-absent-byte-never-delivers-a-command
 (equal (mv-nth 0 (acl2::tp-packet nil partial)) nil)
 :hints (("Goal" :in-theory (enable acl2::tp-packet mv-nth)))))
(defthmd s14-effect-five-old-fields-determine-m1-packet-length-and-busy
 (let* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s))
      (and (equal (s14-uart-received-command env) (and (not (acl2::tp-get :tx s)) (s14-m1-received-frame s)))
           (equal (svex-env-lookup "length" env) (len (acl2::tp-get :tape s)))
           (equal (svex-env-lookup "busy" env) (if (acl2::tp-get :plan s) 1 0)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s))
      :use ((:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
            (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
            (:instance s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer (rst 1))
            (:instance s14-fitted-front-view-is-a-view-of-the-prior-registers (rst 1))
            (:instance s14-uart-physical-receiver-and-parser-publish-the-reference-byte-and-prefix
                (base (s14-public-native-base 1 rx prior))))
      :in-theory (union-theories '(s14-effect-old-service-fields-agree s14-uart-received-command s14-uart-current-prefix
          s14-uart-old-valid-byte s14-m1-received-frame s14-effect-absent-byte-never-delivers-a-command (:e bitp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defund s14-effect-native-old-busy-pair ()
 (list (s14-public-pre-contact "chip/service/busy_Z") (svex-lookup "busy" (s14-physical-reply-metadata-sources))))
(make-event
 (b* ((pair (s14-effect-native-old-busy-pair))
      (receipt (s14-public-proof-for-difference (s14-public-bit-difference (car pair) (cadr pair)) *s14-fitted-completion-inputs*)))
  (value `(defthmd s14-effect-real-service-busy-port-is-the-original-modes-bit
    (implies (svex-env-boolmasks-ok base *s14-fitted-completion-inputs*)
      (equal (svex-eval (car (s14-effect-native-old-busy-pair)) base)
             (svex-eval (cadr (s14-effect-native-old-busy-pair)) base)))
    :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (car (s14-effect-native-old-busy-pair)))
       (rhs (cadr (s14-effect-native-old-busy-pair))) (masks *s14-fitted-completion-inputs*) (proof ',receipt) (env base)))
      :in-theory (union-theories '((:e s14-effect-native-old-busy-pair) (:e car) (:e cdr) (:e s14-public-bit-difference)
            (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof)) (theory 'minimal-theory)) :do-not-induct t))))))
(local (defthmd s14-effect-actual-permit-and-busy-are-the-previous-m1-ownership-and-decoded-command
 (let* ((pre (s14-public-native-pre prior 1 rx))
        (frame (and (not (acl2::tp-get :tx s)) (s14-m1-received-frame s))))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s))
      (and (equal (svex-env-lookup "chip/service/busy_Z" pre) (if (acl2::tp-get :plan s) 1 0))
           (equal (svex-env-lookup "chip/service/n216_7" pre) (if (s14-effect-m1-clear-p frame) 0 1)))))
 :hints (("Goal" :use (s14-effect-five-old-fields-determine-m1-packet-length-and-busy
      s14-effect-actual-released-contacts-follow-fitted-reply-classification
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append (rst 1))
      (:instance s14-effect-real-service-busy-port-is-the-original-modes-bit (base (s14-public-native-base 1 rx prior)))
      (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/busy_Z") (rst 1)))
    :in-theory (union-theories '(s14-effect-native-old-busy-pair s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
           s14-fitted-owner-inputs-known (:e s14-machine-tables) (:e s14-physical-reply-metadata-sources)
           (:e svex-lookup) (:e car) (:e cdr) (:e bitp) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-physical-parked-domain-is-exactly-m1-idle-or-an-accepted-clear
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s))
    (equal (s14-effect-physical-engine-stopped prior 1 rx)
       (or (not (acl2::tp-get :plan s)) (and (not (acl2::tp-get :tx s)) (s14-effect-m1-clear-p (s14-m1-received-frame s))))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s)) :use (s14-effect-actual-permit-and-busy-are-the-previous-m1-ownership-and-decoded-command)
    :in-theory (union-theories '(s14-effect-physical-engine-stopped s14-effect-m1-clear-p (:e s14-effect-m1-clear-p) (:e acl2::tp-kind) (:e acl2::tp-token))
        (theory 'minimal-theory)) :do-not-induct t)))
