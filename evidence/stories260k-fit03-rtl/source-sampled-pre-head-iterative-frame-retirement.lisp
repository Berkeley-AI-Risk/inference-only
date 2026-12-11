(in-package "SV")
(include-book "source-sampled-pre-head-hold-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-service-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-the-retirement-successor-edge-number-is-natural
  (natp (1+ (nfix edge)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame))
       (edge '(cadr frame))
       (ghost '(caddr frame))
       (sampled '(cadddr frame))
       (greedy '(car (cddddr frame)))
       (shadow '(cadr (cddddr frame)))
       (dirty '(caddr (cddddr frame)))
       (tx-cursor '(cadddr (cddddr frame)))
       (cursor '(list 1 0 pc 127 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom ,sampled))
       (env `(s03-source-edge-environment ,prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (configured `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (wait `(s260-pin "wait_clocks" ,configured))
       (next `(s03-sampled-hold-frame-step pin frame))
       (work-next `(mv-nth 0 (s03-work-edge ,env)))
       (observation `(s03-observe-sampled-source-edge ,prior pin ,edge ,ghost))
       (reference-step `(acl2::ts-cycle pin ,edge ,rom ,sampled))
       (reference-next `(mv-nth 0 ,reference-step))
       (cache-next `(acl2::m5d-cache-shadow-step ,rom ,greedy ,shadow ,dirty))
       (physical-next
        `(list ,work-next (1+ (nfix ,edge)) (mv-nth 2 ,observation) ,reference-next
               (mv-nth 0 (acl2::tp-engine ,rom ,greedy))
               (car ,cache-next) (cadr ,cache-next)
               (s14-uart-ghost-next (s03-saved-transmitter ,prior) ,tx-cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre)))))
       (next-marks `(acl2::s03-reference-clock-scratch-marks ,rom ,sampled marks))
       (base
        `((s03-matched-sampled-hold-frame-p frame ,cursor tail marks idle)
          (s03-working-hold-command-frame-p frame)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape ,sampled))
          (member-equal ,code '(9 11))
          (implies (equal ,code 9) (signed-byte-p 64 (cadar (cadr ,tx))))
          (equal (car pin) 1) (bitp (cadr pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,sampled))))
       (header `(s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial ,sampled)
                  ,wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0))
       (wait-related `(implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                        (equal ,wait (acl2::tp-get :wait ,sampled))))
       (record `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,observation) ,reference-next
                   (mv-nth 1 ,reference-step) (mv-nth 2 ,reference-step)))
       (consequences
        `((s03-sampled-pre-head-memory-matches-p (car ,next) ,rom (cadddr ,next)
             (car (cddddr ,next)) tail (cadr (cddddr ,next)) (caddr (cddddr ,next)) ,next-marks)
          (s03-all-marked-scalars-agree-p (car ,next) (acl2::tp-get :ram (cadddr ,next)) ,next-marks)
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider (car ,next)))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root (car ,next)))
          (equal (s03-service-sampler-state (car ,next)) (s03-service-sampler-state ,prior))
          (equal (car (caddr ,next)) (acl2::tp-get :owner (cadddr ,next)))
          (not (acl2::tp-get :tx (cadddr ,next)))
          (s03-saved-transmit-state-matches-reference-p (car ,next) (cadddr (cddddr ,next)) nil)
          (equal (s03-head-contact "result" ,pre) (loghead 64 (cadddr ,tx))))))
    `(progn
       (local (defthmd s03-the-related-iterative-retirement-pin-supplies-the-header-and-command-successor
         (implies (and ,@base)
           (and ,header ,wait-related (s03-working-hold-command-frame-p ,physical-next)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (tx-cursor ,tx-cursor) (age 127))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (prior ,prior) (pins pin) (common ,common))
                        (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                   (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::state ,sampled))
                        (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                   (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,sampled) (acl2::field :tape)))
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-working-hold-command-frame-p
                                               s03-the-retirement-successor-edge-number-is-natural
                                               car-cons cdr-cons (:e <) (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-iterative-retirement-pin-gives-the-measured-service-record
         (implies (and ,@base ,header ,wait-related)
           (and ,record ,@consequences))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-iterative-retirement-matches-the-sampled-service-write-and-restores-both-idle-engines
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (greedy ,greedy) (shadow ,shadow) (dirty ,dirty) (tx-cursor ,tx-cursor)
                                   (physical-wait ,wait) (winner 0))
                        s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors)
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-trained-work-edge
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-terminal-iterative-frame-matches-the-retirement-pin-and-preserves-the-memory-and-command-relations
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p (list pin) ,prior ,edge ,ghost ,rom ,sampled)
                (s03-working-hold-command-frame-p ,next) ,@consequences))
         :hints (("Goal"
                  :use (s03-the-related-iterative-retirement-pin-supplies-the-header-and-command-successor
                        s03-the-related-iterative-retirement-pin-gives-the-measured-service-record
                        s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                        (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)))
                  :in-theory (union-theories '(s03-trained-work-edge car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
