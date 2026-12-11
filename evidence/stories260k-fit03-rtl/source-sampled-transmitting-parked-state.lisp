(in-package "SV")
(include-book "source-sampled-transmitting-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-measured-transmitting-clock-with-a-saved-idle-sampler-has-zero-start
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (tx (acl2::tp-get :tx reference)))
    (implies (and (equal (car pins) 1) tx (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx))
      (equal (s260-pin "start" pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                            (tx (acl2::tp-get :tx reference)))
                 stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths '("sending")))
                 (:instance s03-the-physical-transmitter-and-idle-sampler-disable-completion-and-all-command-strobes
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin cons-equal
                                        (:e s03-known-measured-paths-p) (:e unsigned-byte-p)
                                        (:e equal) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-transmit-clock-from-the-saved-parked-state-preserves-the-reference-agreement-and-parked-state
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next effects commit) (acl2::ts-cycle pins edge rom reference))
       (tx (acl2::tp-get :tx reference))
       (saved (s03-service-sampler-state prior))
       (receiver (s03-receiver-state prior))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (bitp (cadr pins)) tx
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s03-physical-core-engines-are-parked-p prior)
                  (equal (car saved) 0)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference)))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference-next))
           (s03-physical-core-engines-are-parked-p next)
           (equal (s03-service-sampler-state next) saved)
           (s14-rxp (s03-receiver-state next))
           (equal (s14-rx-decode (s03-receiver-state next)) (acl2::tp-get :rx reference-next)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-parked-reply-clock-matches-the-reference-and-preserves-the-idle-sampler-and-receiver-relation
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                            (common (s260-source-configuration)))
                 (:instance s03-the-measured-transmitting-clock-with-a-saved-idle-sampler-has-zero-start
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
