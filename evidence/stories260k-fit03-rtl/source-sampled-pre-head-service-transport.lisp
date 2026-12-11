(in-package "SV")
(include-book "source-sampled-pre-head-core-only-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-idle-transmit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd stories260k-fit03-an-active-pre-head-service-clock-with-matched-core-effects-matches-its-service-record
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       ((mv & record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next events commit) (acl2::ts-cycle pins edge rom sampled))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (tx-cmd (s03-transmit-command pre))
       (tx-word (s03-reference-transmit-word tx-cmd))
       (tx-after (s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor tx-word)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99) (equal (car (s03-service-sampler-state prior)) 0)
                  (equal (car pins) 1) (bitp (cadr pins))
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 1 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait wait))
                  (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
                  (acl2::tp-v2-effects-okp (mv-nth 1 (acl2::ts-core-clock rom sampled))
                    (mv-nth 1 (s03-observed-core-edge prior pins (car ghost) (cadr ghost)))))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next events commit)
           (s14-rxp (s03-receiver-state next))
           (equal (s14-rx-decode (s03-receiver-state next)) (acl2::tp-get :rx reference-next))
           (s03-saved-transmit-state-matches-reference-p next tx-after (acl2::tp-get :tx reference-next)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-physical-cancel-contact-is-the-clear-decision-from-the-binary-uart-history
                            (common (s260-source-configuration)) (core-busy 1) (sampler-busy 0) (done 0))
                 s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
                 (:instance s03-a-released-active-core-clock-without-clear-keeps-the-transmitter-idle (cursor tx-cursor))
                 (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                            (common (s260-source-configuration)))
                 stories260k-fit03-an-active-released-service-clock-with-quiet-side-ports-matches-its-core-and-idle-uart
                 (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                            (acl2::s sampled) (acl2::rom rom) (acl2::pins pins) (acl2::edge edge)))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p
                                        (:e s260-pin-word) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
