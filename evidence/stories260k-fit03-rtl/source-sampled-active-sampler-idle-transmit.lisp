(in-package "SV")
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-an-active-reference-sampler-without-clear-or-completion-requests-no-reply
  (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
    (equal (nth 5 (s03-reference-packet-command-effects packet length 0 1 0 winner)) 0))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-reference-clear-frame-p s03-reference-packet-command-effects
                                        nth car-cons cdr-cons endp (:e equal) (:e eql) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-active-sampler-clock-without-clear-or-completion-keeps-the-transmitter-idle
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (cmd (s03-transmit-command pre))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor (s03-reference-transmit-word cmd))))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 1 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next after nil)
           (equal (s260-pin "uart_tx" post) 1))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (common (s260-source-configuration)) (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled)) (length (len (acl2::tp-get :tape sampled)))
                            (core-busy 0) (sampler-busy 1) (done 0))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-an-active-reference-sampler-without-clear-or-completion-requests-no-reply
                            (length (len (acl2::tp-get :tape sampled)))
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))))
                 (:instance s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-configured-source-edge acl2::s03-sampled-reference-receives-clear-p
                                        (:e s03-known-measured-paths-p) (:e acl2::tp-tx-pin) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
