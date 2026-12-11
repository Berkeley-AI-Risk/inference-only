(in-package "SV")
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-idle-pin-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-complete-nontimeout-packet-keeps-the-prefix-opcode
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait)))
    (implies (and packet (not (eq packet :timeout)))
      (and (<= 2 (len partial))
           (equal (cadr packet) (nth 1 partial)))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 1) (x partial) (y (list byte))))
           :in-theory (enable acl2::ts-parse)))))

(local (defthmd s03-the-physical-packet-header-guarantees-a-byte-opcode-in-every-completed-packet
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait)))
    (implies (and (s03-physical-packet-header-state-p pre partial wait length core-busy sampler-busy done winner)
                  packet (not (eq packet :timeout)))
      (unsigned-byte-p 8 (cadr packet))))
  :hints (("Goal"
           :use s03-a-complete-nontimeout-packet-keeps-the-prefix-opcode
           :in-theory (union-theories '(s03-physical-packet-header-state-p
                                        s03-parser-prefix-matches-registers-p
                                        (:e s03-measured-paths) car-cons cdr-cons
                                        (:e equal) (:e eq))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-released-idle-reference-reply-uses-defined-kind-and-token-words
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

(local (defthmd s03-the-measured-idle-packet-effects-agree-with-the-reference-receiver-and-decoder
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       ((mv packet & &) (acl2::ts-parse (nth 6 rx) partial wait)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial wait length 0 0 0 0))
      (equal (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))
             (s03-reference-packet-command-effects packet length 0 0 0 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-physical-packet-clock-uses-the-command-from-the-actual-uart-byte
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled))
                            (length (len (acl2::tp-get :tape sampled)))
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-idle-service-packet-clock-drives-the-reference-next-uart-bit
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (cmd (s03-transmit-command pre))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor (s03-reference-transmit-word cmd)))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (tape (acl2::tp-get :tape sampled))
       ((mv reference-next & &) (acl2::ts-cycle pins edge rom sampled))
       (tx-next (acl2::tp-get :tx reference-next)))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :phase sampled)) (true-listp tape)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial wait (len tape) 0 0 0 0)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next after tx-next)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx-next)))))
  :hints (("Goal"
           :use (s03-the-measured-idle-packet-effects-agree-with-the-reference-receiver-and-decoder
                 s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                 s03-the-idle-released-reference-pin-clock-exposes-the-packet-reply-and-command-effects
                 (:instance s03-the-physical-packet-header-guarantees-a-byte-opcode-in-every-completed-packet
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled))
                            (byte (nth 6 (acl2::tp-get :rx sampled)))
                            (length (len (acl2::tp-get :tape sampled)))
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance s03-a-released-idle-reference-reply-uses-defined-kind-and-token-words
                            (length (len (acl2::tp-get :tape sampled)))
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))))
           :in-theory (union-theories '(s03-reference-command-reply (:e bitp) (:e eq) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
