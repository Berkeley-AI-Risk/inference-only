(in-package "SV")
(include-book "source-sampled-preterminal-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-parser-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-tape-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-idle-transmit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-saved-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-cursor-from-working-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-preterminal-owner"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-active-physical-sampler-has-a-defined-nonterminal-coordinate-when-two-clocks-remain
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (< 1 (s03-saved-local-sampler-clock-budget saved)))
    (and (unsigned-byte-p 4 (car saved)) (not (equal (car saved) 0))
         (unsigned-byte-p 9 (cadr saved)) (not (and (equal (car saved) 9) (equal (cadr saved) 511)))))
  :hints (("Goal"
           :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                              s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-a-nonterminal-reference-clock-has-an-active-timing-phase-and-has-not-reached-cross-row-511
  (implies (and (acl2::s03-reference-sampler-timing-ready-p sampled)
                (< 1 (acl2::s03-reference-sampler-clocks-left sampled)))
    (and (acl2::tp-get :phase sampled)
         (implies (equal (acl2::tp-get :phase sampled) :cross)
           (< (nfix (acl2::tp-get :row sampled)) 511))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                            (acl2::s sampled)))
           :in-theory (union-theories '(acl2::s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-sampling-tape-length-within-capacity-is-a-defined-counter-word
  (implies (<= (len tape) 128)
    (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-work-cancel-alias-is-the-configured-sampler-clear
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & work &) (s03-work-edge env))
       ((mv & pre &) (s03-configured-source-edge prior pin (s260-source-configuration))))
    (and (equal (s03-head-contact "cancel" work) (svex-env-lookup "clear" pre))
         (equal (s260-pin "rst_n" pre) (svex-env-lookup "rst_n" pre))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("clear" "rst_n"))
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-head-contact s03-measured-paths s260-pin
                                        car-cons cdr-cons cons-equal (:e s03-known-measured-paths-p)
                                        (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (clock `(s03-configured-source-edge prior pin ,common))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(mv-nth 0 ,clock))
       (saved '(s03-service-sampler-state prior))
       (sampler-next `(s03-service-sampler-state ,next))
       (budget `(s03-saved-local-sampler-clock-budget ,saved))
       (reference-clock '(acl2::ts-cycle pin edge rom sampled))
       (reference-next `(mv-nth 0 ,reference-clock))
       (partial '(acl2::tp-get :partial sampled))
       (tape '(acl2::tp-get :tape sampled))
       (wait `(s260-pin "wait_clocks" ,pre))
       (seed '(s03-saved-seed-and-generator prior))
       (transmit-next `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                          (s03-reference-transmit-word (s03-transmit-command (mv-nth 1 ,work)))))
       (base
        `((acl2::tp-pins-p (list pin)) (equal (car pin) 1)
          (equal (car (s03-head-saved-cursor prior)) 0)
          (s03-sampled-numeric-timing-cut-ready-p ,saved) (< 1 ,budget)
          (s03-service-command-state-matches-reference-p prior sampled)
          (s03-saved-parser-fields-defined-p prior) (s03-seed-word-tuple-defined-p ,seed)
          (s03-saved-transmit-state-matches-reference-p prior cursor nil)
          (<= (len ,tape) 128) (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled)))
          (acl2::s03-reference-settings-deadline-p sampled)
          (acl2::s03-reference-sampler-timing-ready-p sampled)
          (equal (acl2::s03-reference-sampler-clocks-left sampled) ,budget)
          (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
          (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (controls `((equal (s260-pin "rst_n" ,pre) 1) (equal (s260-pin "core_busy" ,pre) 0)
                   (equal (s260-pin "sample_busy" ,pre) 1) (equal (s260-pin "done" ,pre) 0)))
       (header
        `((s03-physical-packet-header-state-p ,pre ,partial ,wait (len ,tape) 0 1 0 0)
          (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait sampled)))
          (s03-release-sampling-without-clear-p ,pre)))
       (parser-input `(s03-parser-inputs-defined-at-clock-p ,pre))
       (command-goals
        `((s03-service-command-state-matches-reference-p ,next ,reference-next)
          (s03-saved-parser-fields-defined-p ,next)
          (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))
          (acl2::s03-reference-settings-deadline-p ,reference-next)))
       (timing-goals
        `((equal (car (s03-head-saved-cursor ,next)) 0)
          (s03-sampled-numeric-timing-cut-ready-p ,sampler-next)
          (acl2::s03-reference-sampler-timing-ready-p ,reference-next)
          (equal (s03-saved-local-sampler-clock-budget ,sampler-next) (1- ,budget))
          (equal (acl2::s03-reference-sampler-clocks-left ,reference-next) (1- ,budget))
          (not (mv-nth 2 ,reference-clock))
          (equal (acl2::tp-get :owner ,reference-next) (acl2::tp-get :owner sampled))
          (not (acl2::tp-get :plan ,reference-next))
          (not (acl2::tp-get :tx ,reference-next)))))
    `(progn
       (local (defthmd s03-the-related-active-sampler-supplies-the-real-packet-header-and-release
         (implies (and ,@base)
           (and ,@controls ,@header))
         :hints (("Goal"
                  :use ((:instance s03-the-active-physical-sampler-has-a-defined-nonterminal-coordinate-when-two-clocks-remain
                                   (saved ,saved))
                        s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
                        (:instance s03-the-preterminal-clock-reads-defined-sampler-controls-and-the-saved-core-busy-contact
                                   (pins pin) (common ,common))
                        (:instance s03-a-sampling-tape-length-within-capacity-is-a-defined-counter-word (tape ,tape))
                        (:instance stories260k-fit03-a-related-preterminal-rtl-clock-derives-the-packet-header-and-clear-control
                                   (reference sampled))
                        s03-the-work-cancel-alias-is-the-configured-sampler-clear)
                  :in-theory (union-theories '(s03-release-sampling-without-clear-p car-cons (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-active-sampler-has-defined-inputs-to-the-physical-packet-parser
         (implies (and ,@base ,@controls) ,parser-input)
         :hints (("Goal"
                  :use ((:instance s03-a-sampling-tape-length-within-capacity-is-a-defined-counter-word (tape ,tape))
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (pins pin) (common ,common) (tx nil)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                               (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-preterminal-sampler-pin-preserves-the-physical-command-state
         (implies (and ,@base ,@controls ,@header ,parser-input)
           (and ,@command-goals))
         :hints (("Goal"
                  :use (s03-a-nonterminal-reference-clock-has-an-active-timing-phase-and-has-not-reached-cross-row-511
                        stories260k-fit03-the-released-preterminal-sampler-clock-maintains-the-related-defined-parser-and-settings-deadline
                        (:instance stories260k-fit03-the-preterminal-sampler-counters-retain-the-reference-tape-and-cache-lengths
                                   (physical-wait ,wait))
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-a-released-preterminal-sampler-pin-preserves-the-matching-logical-tape
                                   (tape ,tape))
                        stories260k-fit03-a-released-preterminal-sampler-pin-maintains-the-parked-core-and-saved-generator-and-advances-the-budget
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :tape))
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :seed))
                        (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :rng)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p acl2::tp-pins-p
                                               car-cons cdr-cons (:e endp) (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-preterminal-sampler-clock-keeps-the-idle-serializer-and-tx-high
         (implies (and ,@base ,@controls ,@header)
           (and (s03-saved-transmit-state-matches-reference-p ,next ,transmit-next nil)
                (equal (s260-pin "uart_tx" (mv-nth 2 ,work)) 1)))
         :hints (("Goal"
                  :use ((:instance s03-a-released-active-sampler-clock-without-clear-or-completion-keeps-the-transmitter-idle
                                   (pins pin) (physical-wait ,wait) (winner 0))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-preterminal-sampler-pin-preserves-the-command-relations-and-synchronized-timing
         (implies (and ,@base)
           (and ,@header ,@command-goals ,@timing-goals
                (s03-saved-transmit-state-matches-reference-p ,next ,transmit-next nil)
                (equal (s260-pin "uart_tx" (mv-nth 2 ,work)) 1)))
         :hints (("Goal"
                  :use (s03-the-related-active-sampler-supplies-the-real-packet-header-and-release
                        s03-the-active-sampler-has-defined-inputs-to-the-physical-packet-parser
                        s03-the-related-preterminal-sampler-pin-preserves-the-physical-command-state
                        s03-the-related-preterminal-sampler-clock-keeps-the-idle-serializer-and-tx-high
                        stories260k-fit03-a-released-preterminal-sampler-pin-maintains-the-parked-core-and-saved-generator-and-advances-the-budget
                        (:instance acl2::s03-a-released-nonterminal-reference-pin-advances-the-sampler-timing-one-clock
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled))
                        (:instance acl2::s03-a-released-reference-sampler-pin-before-completion-keeps-the-owner-and-no-core-or-transmit-work
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
