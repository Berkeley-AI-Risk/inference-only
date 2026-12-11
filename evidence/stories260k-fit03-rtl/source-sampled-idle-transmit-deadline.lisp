(in-package "SV")
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-idle-pin-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-packet-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-released-parked-packet-effects-use-the-reference-settings-deadline
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) partial wait)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 0 0 0)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait)))
      (equal (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))
             (s03-reference-packet-command-effects packet length 0 0 0 0))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled)) (length (len (acl2::tp-get :tape sampled)))
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-released-parked-reference-reply-has-defined-transmit-inputs
  (let ((actions (s03-reference-packet-command-effects packet length 0 0 0 0)))
    (implies (implies (and packet (not (eq packet :timeout))) (unsigned-byte-p 8 (cadr packet)))
      (and (bitp (nth 5 actions))
           (implies (equal (nth 5 actions) 1)
             (and (unsigned-byte-p 8 (nth 7 actions)) (unsigned-byte-p 9 (nth 6 actions)))))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-packet-command-effects acl2::tp-kind nth bitp
                            unsigned-byte-p integer-range-p (:e binary-logior))
                           (acl2::tp-crc acl2::tp-token acl2::tp-get))
           :do-not-induct t))))

(local (defthmd s03-a-nontimeout-parser-event-always-carries-a-packet-list
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait)))
    (implies (and packet (not (eq packet :timeout))) (consp packet)))
  :hints (("Goal" :in-theory (enable acl2::ts-parse) :do-not-induct t))))

(defthmd s03-a-released-idle-clock-with-matching-settings-deadline-drives-the-reference-next-uart-bit
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (cmd (s03-transmit-command pre))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor (s03-reference-transmit-word cmd)))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (tape (acl2::tp-get :tape sampled))
       (tx-next (acl2::tp-get :tx (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled)) (true-listp tape)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-parser-prefix-p partial) (s03-settings-byte-list-p partial)
                  (implies (nth 6 rx) (unsigned-byte-p 8 (nth 6 rx)))
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 0)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next after tx-next)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx-next)))))
  :hints (("Goal"
           :use (s03-the-released-parked-packet-effects-use-the-reference-settings-deadline
                 s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                 s03-the-idle-released-reference-pin-clock-exposes-the-packet-reply-and-command-effects
                 (:instance s03-reference-parsing-preserves-a-defined-bounded-prefix-and-decodes-a-byte-opcode
                            (partial (acl2::tp-get :partial sampled))
                            (wait (acl2::tp-get :wait sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))))
                 (:instance s03-a-nontimeout-parser-event-always-carries-a-packet-list
                            (partial (acl2::tp-get :partial sampled))
                            (wait (acl2::tp-get :wait sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled))))
                 (:instance s03-a-released-parked-reference-reply-has-defined-transmit-inputs
                            (length (len (acl2::tp-get :tape sampled)))
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))))
           :in-theory (union-theories '(s03-reference-command-reply (:e bitp) (:e eq) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
