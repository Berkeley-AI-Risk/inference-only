(in-package "SV")
(include-book "source-sampler-reference-terminal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-completion-without-clear-chooses-the-sampled-reply-fields
  (let ((actions (s03-reference-packet-command-effects packet length core-busy sampler-busy 1 winner)))
    (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
      (and (equal (nth 5 actions) 1)
           (equal (nth 6 actions) winner)
           (equal (nth 7 actions) #x81))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects
                                        acl2::s03-sampled-reference-clear-frame-p nth
                                        car-cons cdr-cons (:e endp) (:e zp) (:e binary-+)
                                        (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-completion-clock-routes-the-measured-winner-to-the-transmitter
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (rx (acl2::tp-get :rx sampled))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) rx)
                  (s03-physical-packet-header-state-p configured partial wait length core-busy sampler-busy 1 winner)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (equal (nth 5 actions) 1)
           (equal (nth 6 actions) winner)
           (equal (nth 7 actions) #x81))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-physical-packet-clock-uses-the-command-from-the-actual-uart-byte
                            (partial (acl2::tp-get :partial sampled)) (wait (acl2::tp-get :wait sampled))
                            (done 1))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-completion-without-clear-chooses-the-sampled-reply-fields
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))))
           :in-theory (union-theories '(s03-configured-source-edge
                                        acl2::s03-sampled-reference-receives-clear-p (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-matching-live-final-cdf-row-drives-done-and-the-reference-winner
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (crosses (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                                     (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled)))
       (winner (if crosses 511 (acl2::tp-get :selected sampled))))
    (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "row") pre) 511))
      (and (equal (s260-pin "done" pre) 1)
           (equal (s260-pin "winner" pre) winner)
           (unsigned-byte-p 9 winner))))
  :hints (("Goal"
           :use (s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                 (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-terminal-physical-cdf-clock-starts-the-reference-token-frame
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre))))
       (tx-next (acl2::tp-get :tx (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-cdf-physical-fields-match-reference-p pre sampled)
                  (equal (s260-pin "clear" pre) 0) (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (equal (s260-pin '("sampler" . "row") pre) 511)
                  (s03-physical-packet-header-state-p configured (acl2::tp-get :partial sampled)
                    (acl2::tp-get :wait sampled) (len (acl2::tp-get :tape sampled))
                    core-busy sampler-busy (s260-pin "done" pre) (s260-pin "winner" pre))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil))
      (and (s03-saved-transmit-state-matches-reference-p next after tx-next)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx-next)))))
  :hints (("Goal"
           :use ((:instance s03-a-matching-live-final-cdf-row-drives-done-and-the-reference-winner
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-released-completion-clock-routes-the-measured-winner-to-the-transmitter
                            (length (len (acl2::tp-get :tape sampled)))
                            (winner (s260-pin "winner" (mv-nth 1 (s03-work-edge
                                                                  (s03-source-edge-environment prior pins common))))))
                 s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                 (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p unsigned-byte-p integer-range-p
                                        natp (:e bitp) (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
