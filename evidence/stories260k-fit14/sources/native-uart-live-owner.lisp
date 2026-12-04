(in-package "SV")
(include-book "native-uart-to-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-uart-physical-completion" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
; Completion is relevant only for a live engine which the decoded frame
; allows to continue. Hardware itself blocks completion at all other clocks.
(defund s14-uart-m1-live-owner-inputs (prior rst rx rom s)
 (b* ((base (s14-public-native-base rst rx prior))
      (env (s14-fitted-metadata-env base))
      (front (s14-front-view (s14-native-front-view prior)))
      (mode (s14-fitted-public-mode prior))
      (busy (acl2::tp-get :plan s))
      (packet (s14-m1-received-frame s))
      (done (svex-env-lookup "done" env)))
  (and (equal (nth 6 (car front)) (nth 6 (acl2::tp-get :rx s)))
       (equal (cadr front) (acl2::tp-get :partial s))
       (equal (car mode) (if busy 1 0))
       (equal (caddr mode) (len (acl2::tp-get :tape s)))
       (implies (and busy (not (s14-clear-frame-p packet)))
        (and (equal done (if (s14-m1-terminal-edge rom s) 1 0))
             (implies (s14-m1-terminal-edge rom s)
               (equal (svex-env-lookup "winner" env) (s14-m1-terminal-winner rom s))))))))
(local (defthmd s14-uart-old-phase-and-inputs-produce-the-m1-command
 (b* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (not (s14-ghost-view phase))
                (s14-ghost-agrees (s14-fitted-transmitter-view prior) phase)
                (s14-native-legal-control-statep prior) (s14-uart-m1-live-owner-inputs prior 1 rx rom s))
     (equal (s14-uart-received-command env) (s14-m1-received-frame s))))
 :hints (("Goal" :use ((:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
       (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
       (:instance s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer (rst 1))
       (:instance s14-fitted-front-view-is-a-view-of-the-prior-registers (rst 1))
       (:instance s14-uart-ghost-phase-determines-the-physical-sending-register
          (transmitter (s14-fitted-transmitter-view prior)))
       (:instance s14-uart-physical-receiver-and-parser-publish-the-reference-byte-and-prefix
          (base (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(s14-uart-received-command s14-uart-current-prefix s14-uart-old-valid-byte
          s14-m1-received-frame s14-uart-m1-live-owner-inputs (:e bitp))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-uart-engine-supplies-terminal-information-only-while-it-owns-the-clock
 (implies (and (eql rst 1) (bitp rx) (s14-native-legal-control-statep prior)
               (not (s14-ghost-view phase)) (s14-ghost-agrees (s14-fitted-transmitter-view prior) phase)
               (s14-uart-m1-live-owner-inputs prior rst rx rom s))
    (s14-uart-m1-serial-owner-cut prior rst rx rom s))
 :hints (("Goal" :use (s14-uart-old-phase-and-inputs-produce-the-m1-command
       s14-uart-legal-native-state-types-the-request-and-the-command-cut
       s14-done-never-overrides-clear-and-never-occurs-without-an-owner
       s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer)
     :in-theory (union-theories '(s14-uart-m1-live-owner-inputs s14-uart-m1-serial-owner-cut
          s14-uart-qualified-completion s14-reply-classification-inputs-p bitp (:e bitp))
                  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
