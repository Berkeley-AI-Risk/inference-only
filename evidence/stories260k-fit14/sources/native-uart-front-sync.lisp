(in-package "SV")
(include-book "native-uart-original-front" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-physical-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-m1-record" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-native-front-agrees-with-original (prior s)
  (equal (s14-front-view (s14-native-front-view prior))
         (list (acl2::tp-get :rx s) (acl2::tp-get :partial s))))

(local
 (defthmd s14-parser-and-reply-metadata-read-the-same-done-and-sending
  (let ((parser (s14-native-parser-source-inputs base))
        (reply (s14-fitted-metadata-env base)))
    (and (equal (svex-env-lookup "done" parser) (svex-env-lookup "done" reply))
         (equal (svex-env-lookup "sending" parser) (svex-env-lookup "sending" reply))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-native-parser-source-inputs s14-fitted-metadata-env
       svex-env-lookup-of-svex-alist-eval (:e s14-public-parser-sources)
       (:e s14-physical-reply-metadata-sources) (:e svex-lookup))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-uart-phase-determines-the-real-old-sending
  (implies (s14-uart-m1-state-and-phase-agree prior phase s)
           (equal (caar (s14-fitted-transmitter-view prior))
                  (if (acl2::tp-get :tx s) 1 0)))
  :hints (("Goal"
    :use ((:instance s14-uart-ghost-phase-determines-the-physical-sending-register
                     (transmitter (s14-fitted-transmitter-view prior))))
    :in-theory (union-theories '(s14-uart-m1-state-and-phase-agree) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-release-clock-preserves-the-original-full-receiver-and-parser
 (let* ((base (s14-public-native-base 1 rx prior))
        (next (s14-public-native-high prior 1 rx))
        (pins (list 1 rx))
        (next-s (mv-nth 0 (acl2::tp-cycle pins edge rom s)))
        (commit (mv-nth 2 (acl2::tp-cycle pins edge rom s))))
   (implies (and (bitp rx)
                 (s14-native-legal-control-statep prior)
                 (s14-uart-m1-state-and-phase-agree prior phase s)
                 (s14-native-front-agrees-with-original prior s)
                 (equal (svex-env-lookup "done" (s14-fitted-metadata-env base))
                        (if commit 1 0)))
     (s14-native-front-agrees-with-original next next-s)))
 :hints (("Goal"
   :use ((:instance s14-native-serial-and-owner-control-step (rst 1))
         (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
         (:instance s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer (rst 1))
         (:instance s14-parser-and-reply-metadata-read-the-same-done-and-sending
                    (base (s14-public-native-base 1 rx prior)))
         s14-original-uart-phase-determines-the-real-old-sending
         (:instance s14-original-source-receiver-and-parser-advance-by-the-fitted-reference-formula
                    (rst 1))
         (:instance s14-original-front-formula-only-reads-reset-rx-sending-and-done
           (rst 1) (front (list (acl2::tp-get :rx s) (acl2::tp-get :partial s)))
           (sending (if (acl2::tp-get :tx s) 1 0))
           (busy (svex-env-lookup "busy"
                    (s14-native-parser-source-inputs (s14-public-native-base 1 rx prior))))
           (length (svex-env-lookup "length"
                    (s14-native-parser-source-inputs (s14-public-native-base 1 rx prior))))
           (other-busy (if (acl2::tp-get :plan s) 1 0))
           (other-length (len (acl2::tp-get :tape s)))
           (done (if (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s)) 1 0))))
   :in-theory (union-theories '(s14-native-front-agrees-with-original
                s14-native-legal-control-statep s14-native-front-sample
                car-cons cdr-cons (:e bitp))
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reset-establishes-the-original-full-receiver-and-parser
 (implies (bitp rx)
          (s14-native-front-agrees-with-original
            (s14-public-native-high prior 0 rx) (acl2::tp-reset)))
 :hints (("Goal"
   :use ((:instance s14-native-serial-frontend-has-its-m1-reset-state (old prior)))
   :in-theory (union-theories '(s14-native-front-agrees-with-original s14-reset-state-actual
              s14-native-observed-rise s14-public-native-high (:e s14-front-view)
              (:e acl2::tp-reset) (:e acl2::tp-get) car-cons cdr-cons)
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-original-command-chooses-the-actual-fitted-clear-permit
 (implies (and (bitp rx)
               (s14-native-legal-control-statep prior)
               (s14-uart-m1-state-and-phase-agree prior phase s)
               (s14-native-front-agrees-with-original prior s)
               (not (acl2::tp-get :tx s)))
  (equal (svex-env-lookup "chip/service/n216_7"
                         (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
         (if (s14-clear-frame-p (s14-m1-received-frame s)) 0 1)))
 :hints (("Goal"
   :use ((:instance s14-native-serial-and-owner-control-step (rst 1))
         (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
         (:instance s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer (rst 1))
         (:instance s14-parser-and-reply-metadata-read-the-same-done-and-sending
                    (base (s14-public-native-base 1 rx prior)))
         s14-original-uart-phase-determines-the-real-old-sending)
   :in-theory (union-theories '(s14-native-front-agrees-with-original
                s14-native-legal-control-statep s14-native-front-sample
                s14-ref-clear-step s14-m1-received-frame nth (:e zp) (:e binary-+)
                (:e 4vec-concat) (:e 4vec-bitnot) (:e bitp) car-cons cdr-cons)
              (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
