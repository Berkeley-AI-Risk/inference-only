(in-package "SV")
(include-book "source-sampled-step-launch-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-low-physical-respond-pin-keeps-the-packet-response-flag-low
  (implies (equal (s260-pin "respond" pre) 0)
    (equal (nth 5 (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths s260-pin
                                        take nth binary-append car-cons cdr-cons
                                        (:e nfix) (:e zp) (:e binary-+) (:e endp) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-accepted-physical-step-keeps-the-serializer-and-the-external-pin-idle
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait (acl2::tp-get :wait sampled)))
                  (< 0 length) (<= length 128)
                  (acl2::s03-sampled-reference-receives-step-p sampled)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next after nil)
           (equal (s260-pin "uart_tx" post) 1))))
  :hints (("Goal"
           :use (s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
                 s03-the-work-clock-measures-the-binary-reset-input
                 s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                 (:instance s03-a-low-physical-respond-pin-keeps-the-packet-response-flag-low
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '((:e equal) (:e bitp) (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
