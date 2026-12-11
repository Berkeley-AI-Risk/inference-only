(in-package "SV")
(include-book "source-sampled-transmitting-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmit-command-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-parked-iterative-bindings-include-the-parked-core-word
  (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
    (s260-binding-agrees-p *s03-parked-observer-busy-binding* env))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p)))))

(local (defthmd s03-physical-core-busy-specializes-to-zero-on-the-parked-binding
  (equal (s260-specialize-expressions *s03-parked-observer-busy-expression*
                                     *s03-parked-observer-busy-binding*)
         '(0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
  (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
    (equal (s260-pin "core_busy" (mv-nth 1 (s03-work-edge env))) 0))
  :hints (("Goal"
           :use (s03-parked-iterative-bindings-include-the-parked-core-word
                 s03-physical-core-busy-specializes-to-zero-on-the-parked-binding
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-parked-observer-busy-expression*)
                            (bindings *s03-parked-observer-busy-binding*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("core_busy"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p)
                                        (:e svex-kind) (:e svex-quote->val) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-matched-transmitter-is-sending-in-the-instrumented-work-clock
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (car pins) 1) tx
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx))
      (equal (s260-pin "sending" pre) 1)))
  :hints (("Goal"
           :use (s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("sending")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin cons-equal
                                        (:e s03-known-measured-paths-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-parked-reply-clock-matches-the-reference-and-preserves-the-idle-sampler-and-receiver-relation
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv next record &) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next effects commit) (acl2::ts-cycle pins edge rom reference))
       (tx (acl2::tp-get :tx reference))
       (saved (s03-service-sampler-state prior))
       (rx (s03-receiver-state prior))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (bitp (cadr pins)) tx
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
                  (equal (car saved) 0) (s14-rxp rx) (equal (s14-rx-decode rx) (acl2::tp-get :rx reference)))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference-next))
           (equal (s03-service-sampler-state next) saved)
           (s14-rxp (s03-receiver-state next))
           (equal (s14-rx-decode (s03-receiver-state next)) (acl2::tp-get :rx reference-next)))))
  :hints (("Goal"
           :use ((:instance s03-the-matched-transmitter-is-sending-in-the-instrumented-work-clock
                            (common (s260-source-configuration)) (tx (acl2::tp-get :tx reference)))
                 (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-work-clock-measures-the-binary-reset-input (common (s260-source-configuration)))
                 (:instance stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
                            (common (s260-source-configuration)))
                 (:instance s03-the-physical-transmitter-and-idle-sampler-disable-completion-and-all-command-strobes
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 stories260k-fit03-a-parked-source-transmit-clock-matches-the-advancing-reference-frame-and-emits-no-work
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                            (common (s260-source-configuration)) (sampled reference))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "clear" "seed_write" "score_write"))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-a-released-physical-idle-sampler-with-both-writes-disabled-preserves-all-its-saved-words
                            (common (s260-source-configuration)))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env prior)))
           :in-theory (union-theories '(s03-configured-source-edge s03-trained-work-edge s03-measured-paths s260-pin
                                        cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e unsigned-byte-p)
                                        (:e equal) (:e bitp) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
