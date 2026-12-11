(in-package "SV")
(include-book "source-sampled-clear-core-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-clear-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-clear-command-actions-cancel-the-current-work-and-choose-the-clear-reply
  (let ((actions (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner)))
    (implies (acl2::s03-sampled-reference-clear-frame-p packet)
      (and (equal (nth 1 actions) 1)
           (implies (equal done 0)
             (and (equal (nth 5 actions) 1)
                  (equal (nth 6 actions) 0)
                  (equal (nth 7 actions) #x82))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e eq) (:e eql) (:e equal)
                                        (:e zp) (:e binary-+) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-normalized-clear-action-is-the-actual-clear-contact
  (equal (nth 1 (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre)))
         (s260-pin "clear" pre))
  :hints (("Goal"
           :in-theory (e/d (s03-packet-observable-effects s03-measured-paths s260-pin take nth)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-released-physical-clear-edge-selects-the-actual-clear-reply-pins
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (done (s260-pin "done" pre))
       (actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre))))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length
                                                     core-busy sampler-busy done winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (acl2::s03-sampled-reference-receives-clear-p sampled))
      (and (equal (s260-pin "clear" pre) 1)
           (equal done 0)
           (equal (nth 5 actions) 1)
           (equal (nth 6 actions) 0)
           (equal (nth 7 actions) #x82))))
  :hints (("Goal"
           :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled))
                            (done (s260-pin "done" (mv-nth 1 (s03-work-edge
                                                        (s03-source-edge-environment prior pins common))))))
                 (:instance s03-clear-command-actions-cancel-the-current-work-and-choose-the-clear-reply
                            (done (s260-pin "done" (mv-nth 1 (s03-work-edge
                                                        (s03-source-edge-environment prior pins common)))))
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                               (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))))
                 (:instance s03-an-accepted-physical-clear-emits-no-observed-core-or-tape-work
                            (env (s03-source-edge-environment prior pins common))
                            (owner nil) (earlier-reads nil))
                 (:instance s03-the-normalized-clear-action-is-the-actual-clear-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge acl2::s03-sampled-reference-receives-clear-p
                                        (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-reading-a-reference-field-after-one-update
  (equal (acl2::tp-get key (acl2::tp-set field value sampled))
         (if (equal key field) value (acl2::tp-get key sampled)))
  :hints (("Goal" :induct (put-assoc-equal field value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-the-released-reference-clear-clock-starts-the-zero-token-82-frame
  (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled))
                (acl2::s03-sampled-reference-receives-clear-p sampled))
    (equal (acl2::tp-get :tx (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
           (list (acl2::tp-frame #x5a #x82 0) 0)))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
           :in-theory (union-theories '(acl2::tp-reply s03-reading-a-reference-field-after-one-update
                                        mv-nth car-cons (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-reference-clear-command-drives-the-actual-serial-reply-and-cancels-the-source
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre))))
       (tx (acl2::tp-get :tx (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))))
    (implies (and (equal (car pins) 1) (equal (s260-pin "rst_n" pre) 1)
                  (not (acl2::tp-get :tx sampled)) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (s03-physical-packet-header-state-p configured partial physical-wait length
                                                     core-busy sampler-busy (s260-pin "done" pre) winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (acl2::s03-sampled-reference-receives-clear-p sampled))
      (and (equal (s260-pin "clear" pre) 1)
           (s03-saved-transmit-state-matches-reference-p next after tx)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx)))))
  :hints (("Goal"
           :use (s03-the-released-physical-clear-edge-selects-the-actual-clear-reply-pins
                 s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                 s03-the-released-reference-clear-clock-starts-the-zero-token-82-frame)
           :in-theory (union-theories '((:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
