(in-package "SV")
(include-book "native-effect-launch-strobe" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-launch-request" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-launch-metadata-lookup
 (implies (svex-lookup name (s14-physical-reply-metadata-sources))
   (equal (svex-eval (s14-effect-metadata-term name) base) (svex-env-lookup name (s14-fitted-metadata-env base))))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-metadata-term s14-fitted-metadata-env
                  svex-env-lookup-of-svex-alist-eval) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-launch-literal-pin-width
 (implies (bitp (svex-env-lookup "service_rst_n" base))
      (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) base) (svex-env-lookup "service_rst_n" base)))
 :hints (("Goal" :in-theory (enable bitp s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd s14-effect-routed-frame-strobe-detects-actual-parsed-packet
 (let* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base)))
   (equal (svex-eval (s14-effect-received-frame-strobe) base) (if (s14-effect-complete-received-p env) 1 0)))
 :hints (("Goal" :use ((:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1)))
     :in-theory (union-theories '(s14-effect-received-frame-strobe s14-effect-launch-metadata-lookup
       s14-effect-fit-selects-on-real-four-valued-equality s14-effect-complete-received-p s14-effect-launch-literal-pin-width
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e s14-physical-reply-metadata-sources) (:e svex-lookup)
       (:e bitp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-effect-fitted-post-busy-is-known
 (implies (and (bitp rx) (s14-fitted-owner-inputs-known prior 1 rx))
       (bitp (svex-env-lookup "chip/service/busy_Z" (s14-public-native-post prior 1 rx))))
 :hints (("Goal" :cases ((equal (svex-eval (s14-effect-post-contact "chip/service/busy_Z")
                   (s14-public-native-base 1 rx prior)) 1))
    :use ((:instance s14-effect-next-fitted-busy-contact-is-one-known-bit (base (s14-public-native-base 1 rx prior)))
          (:instance s14-effect-real-post-contact-from-the-true-rising-clock (wire "chip/service/busy_Z") (rst 1)))
    :in-theory (union-theories '(s14-effect-after-busy-pair s14-fitted-owner-inputs-known
        s14-effect-fit-selects-on-real-four-valued-equality svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
        (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) bitp car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-routed-launch-sample-is-the-original-m1-scheduler
 (let* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base))
        (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
        (frame (s14-uart-received-command env)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior))
    (equal (and (eql (svex-env-lookup "chip/service/busy_Z" pre) 0)
                (eql (svex-env-lookup "chip/service/busy_Z" post) 1))
           (and (eql (svex-env-lookup "busy" env) 0)
                (s14-effect-step-length-p frame (svex-env-lookup "length" env))))))
 :hints (("Goal" :use (s14-effect-complete-idle-command-with-no-response-is-original-step
       s14-effect-routed-frame-strobe-detects-actual-parsed-packet
       (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
       (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
       (:instance s14-transmit-data-widths-follow-from-prior-native-inputs (env (s14-public-native-base 1 rx prior)))
       (:instance s14-effect-native-busy-rises-iff-an-idle-complete-request-launches-without-reply (base (s14-public-native-base 1 rx prior)))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/busy_Z") (rst 1))
       (:instance s14-effect-real-post-contact-from-the-true-rising-clock (wire "chip/service/busy_Z") (rst 1))
       (:instance s14-public-transmit-prior-ports-or-state (replyp t) (idx 0) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-effect-launch-pair s14-fitted-owner-inputs-known s14-effect-launch-metadata-lookup
        s14-effect-fit-selects-on-real-four-valued-equality s14-public-tx-source-series nth (:e zp)
        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e natp) (:e <)
        (:e s14-physical-reply-metadata-sources) (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr)
        bitp car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-effect-old-busy-sample-is-the-m1-plan
 (let ((pre (s14-public-native-pre prior 1 rx)))
  (implies (and (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s))
      (equal (svex-env-lookup "chip/service/busy_Z" pre) (if (acl2::tp-get :plan s) 1 0))))
 :hints (("Goal" :use (s14-effect-five-old-fields-determine-m1-packet-length-and-busy
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-effect-real-service-busy-port-is-the-original-modes-bit (base (s14-public-native-base 1 rx prior)))
      (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/busy_Z") (rst 1)))
    :in-theory (union-theories '(s14-effect-native-old-busy-pair s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
           s14-fitted-owner-inputs-known (:e s14-machine-tables) (:e s14-physical-reply-metadata-sources)
           (:e svex-lookup) (:e car) (:e cdr) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-effect-nonempty-tape-has-positive-length (equal (< 0 (len tape)) (consp tape))
   :hints (("Goal" :induct (len tape) :in-theory (enable len)))))
(defthmd s14-effect-real-service-busy-rises-exactly-on-original-m1-step
 (let ((pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s))
    (equal (and (eql (s14-control-sample :busy pre) 0) (eql (s14-control-sample :busy post) 1))
       (and (not (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
           (s14-effect-m1-admit-step-p (s14-m1-received-frame s) (acl2::tp-get :tape s))))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (acl2::tp-get :plan s))
    :use (s14-effect-routed-launch-sample-is-the-original-m1-scheduler
          s14-effect-old-busy-sample-is-the-m1-plan s14-effect-fitted-post-busy-is-known
          s14-effect-five-old-fields-determine-m1-packet-length-and-busy
          (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
          (:instance s14-effect-actual-before-after-environments (rst 1))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
                  (wire "chip/service/busy_Z") (name :busy) (snapshot (s14-public-native-pre prior 1 rx)))
          (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
                  (wire "chip/service/busy_Z") (name :busy) (snapshot (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-effect-step-length-p s14-effect-m1-admit-step-p s14-effect-nonempty-tape-has-positive-length
        (:e acl2::tp-kind) (:e acl2::tp-token) (:e bitp) (:e assoc-equal) (:e car) (:e cdr) (:e stringp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
