(in-package "SV")
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-preterminal-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-preterminal-timing-invariant-defines-nonterminal-phase-and-row
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (< 1 (s03-saved-local-sampler-clock-budget saved)))
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))
         (unsigned-byte-p 9 (cadr saved)) (not (and (equal (car saved) 9) (equal (cadr saved) 511)))))
  :hints (("Goal"
           :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                              s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-a-timed-reference-sampling-phase-is-active
  (implies (acl2::s03-reference-sampler-timing-ready-p sampled)
    (acl2::tp-get :phase sampled))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom 'acl2::*s14-trained-rom*)
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (next `(mv-nth 0 ,work))
       (pre `(mv-nth 1 ,work))
       (post `(mv-nth 2 ,work))
       (observation '(s03-observe-sampled-source-edge prior pin edge ghost))
       (record `(mv-nth 1 ,observation))
       (ghost-next `(mv-nth 2 ,observation))
       (reference `(acl2::ts-cycle pin edge ,rom sampled))
       (ref-next `(mv-nth 0 ,reference))
       (effects `(mv-nth 1 ,reference))
       (saved '(s03-service-sampler-state prior))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (base `((acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (< 1 (s03-saved-local-sampler-clock-budget ,saved))
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (equal (car ghost) (acl2::tp-get :owner sampled))
               (s03-source-preterminal-sampler-operands-match-p ,saved ,pre sampled)))
       (no-reply
        `((s03-release-sampling-without-clear-p ,configured)
          (equal (s260-pin "uart_tx" ,post) 1)
          (not (acl2::tp-get :tx ,ref-next))
          (not (mv-nth 2 ,reference))
          (equal (acl2::tp-get :owner ,ref-next) (acl2::tp-get :owner sampled)))))
    `(progn
       (local (defthmd s03-the-matched-preterminal-sampler-has-no-reply-and-retains-the-reference-owner
         (implies (and ,@base)
           (and ,@no-reply))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-related-released-preterminal-sampler-pin-preserves-the-command-relations-and-synchronized-timing
                                   (rom ,rom)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-only-observed-preterminal-work-matches-the-actual-reference-events-in-order
         (implies (and ,@base ,@no-reply)
           (and (equal (cadr ,record) ,effects)
                (equal (car ,ghost-next) (acl2::tp-get :owner ,ref-next))
                (s03-physical-core-engines-are-parked-p ,next)))
         :hints (("Goal"
                  :use ((:instance s03-the-preterminal-timing-invariant-defines-nonterminal-phase-and-row
                                   (saved ,saved))
                        stories260k-fit03-the-defined-released-preterminal-sampler-has-only-sampler-work-and-keeps-the-core-engines-parked
                        (:instance s03-the-preterminal-sampler-record-has-only-the-measured-phase-effects (pins pin))
                        (:instance stories260k-fit03-the-preterminal-sampler-observations-match-every-reference-sampler-phase-with-related-operands
                                   (pins pin))
                        s03-a-timed-reference-sampling-phase-is-active
                        (:instance acl2::s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-preterminal-sampler-clock-matches-the-full-uart-and-sampler-record
         (implies (and ,@base)
           (and (s03-sampled-clock-record-agrees-p ,rom ,record ,ref-next ,effects (mv-nth 2 ,reference))
                (equal (car ,ghost-next) (acl2::tp-get :owner ,ref-next))
                (s03-physical-core-engines-are-parked-p ,next)))
         :hints (("Goal"
                  :use (s03-the-matched-preterminal-sampler-has-no-reply-and-retains-the-reference-owner
                        s03-the-only-observed-preterminal-work-matches-the-actual-reference-events-in-order
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                                   (pins pin))
                        (:instance acl2::s03-the-sampler-effects-of-an-actual-released-reference-pin-use-exact-v2-matching
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)
                                   (acl2::observed (cadr ,record))))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                               s03-sampled-clock-record-agrees-p s03-trained-work-edge
                                               (:e acl2::tp-tx-pin) (:e s260-pin-word) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
