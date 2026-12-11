(in-package "SV")
(include-book "source-sampled-pre-head-intake-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-nonretiring-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-derived-hold-headers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-idle-transmit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-related-intake-memory-has-a-valid-saved-schedule-cursor
  (implies (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-intake-frame-command-state-projects-to-the-related-receiver
  (implies (s03-working-hold-command-frame-p frame)
    (and (s14-rxp (s03-receiver-state (car frame)))
         (equal (s14-rx-decode (s03-receiver-state (car frame)))
                (acl2::tp-get :rx (cadddr frame)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-working-hold-command-frame-p s03-service-command-state-matches-reference-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defund s03-matched-pre-issue-intake-frame-p (frame cursor tail marks)
  (b* (((list prior & ghost sampled greedy shadow dirty tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       (pc (caddr cursor)))
    (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
         (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
         (equal (s03-pre-head-saved-cursor prior) cursor)
         (s14-progress-domain cursor) (natp pc) (< pc 98)
         (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
         (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
         (equal (car (s03-service-sampler-state prior)) 0)
         (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
         (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
         (equal (car ghost) (acl2::tp-get :owner sampled))
         (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil))))

(local (defthm s03-the-intake-successor-edge-number-is-natural
  (natp (1+ (nfix edge)))))

(local (defthmd s03-intake-cursor-age-is-natural-with-time-left-in-either-slot
  (implies (member-equal age '(0 1))
    (and (natp age) (< age 7) (< age 127)
         (equal (1+ age) (if (equal age 0) 1 2))))))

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
       (cursor '(cadddr (cddddr frame)))
       (start '(list 1 0 pc age i j k ell pos limit))
       (end '(list 1 0 pc (1+ age) i j k ell pos limit))
       (env `(s03-source-edge-environment ,prior pin ,common))
       (work `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,work))
       (configured `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (wait `(s260-pin "wait_clocks" ,configured))
       (next `(s03-sampled-hold-frame-step pin frame))
       (ts-step `(acl2::ts-cycle pin ,edge ,rom ,sampled))
       (rtl-next `(mv-nth 0 ,work))
       (ref-next `(mv-nth 0 ,ts-step))
       (cache `(acl2::m5d-cache-shadow-step ,rom ,greedy ,shadow ,dirty))
       (physical-next `(list ,rtl-next (1+ (nfix ,edge))
                         (mv-nth 2 (s03-observe-sampled-source-edge ,prior pin ,edge ,ghost))
                         ,ref-next (mv-nth 0 (acl2::tp-engine ,rom ,greedy))
                         (car ,cache) (cadr ,cache)
                         (s14-uart-ghost-next (s03-saved-transmitter ,prior) ,cursor
                           (s03-reference-transmit-word (s03-transmit-command ,pre)))))
       (base `((s03-matched-pre-issue-intake-frame-p frame ,start tail marks)
               (s03-working-hold-command-frame-p frame)
               (member-equal age '(0 1))
               (equal (car pin) 1) (bitp (cadr pin))
               (not (acl2::s03-sampled-reference-receives-clear-p ,sampled))))
       (header `((s03-physical-packet-header-state-p ,configured (acl2::tp-get :partial ,sampled)
                   ,wait (len (acl2::tp-get :tape ,sampled)) 1 0 0 0)
                 (implies (equal (cadr (acl2::tp-get :partial ,sampled)) 3)
                   (equal ,wait (acl2::tp-get :wait ,sampled)))
                 (equal (s03-head-contact "cancel" ,pre) 0)))
       (frame-goals `((s03-matched-pre-issue-intake-frame-p ,next ,end tail marks)
                      (s03-working-hold-command-frame-p ,next))))
    `(progn
       (local (defthmd s03-a-related-intake-frame-supplies-the-physical-header-and-cancel
         (implies (and ,@base)
           (and ,@header))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (tx-cursor ,cursor)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-an-intake-successor-keeps-the-related-command-and-parser-state
         (implies (and ,@base)
           (s03-working-hold-command-frame-p ,physical-next))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (tx-cursor ,cursor))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (prior ,prior) (pins pin) (common ,common))
                        (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                   (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::state ,sampled))
                        (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                   (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,sampled) (acl2::field :tape)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               s03-the-intake-successor-edge-number-is-natural
                                               car-cons cdr-cons (:e <) (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-released-related-intake-clock-carries-the-frame-into-its-next-age
         (implies (and ,@base ,@header)
           (s03-matched-pre-issue-intake-frame-p ,physical-next ,end tail marks))
         :hints (("Goal"
                  :use (s03-the-intake-frame-command-state-projects-to-the-related-receiver
                        (:instance stories260k-fit03-a-released-intake-service-clock-retains-the-current-transaction-and-working-state
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (greedy ,greedy)
                                   (shadow ,shadow) (dirty ,dirty) (physical-wait ,wait) (winner 0))
                        (:instance stories260k-fit03-a-released-pre-head-service-clock-before-retirement-keeps-the-transaction-and-marked-scalars
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (greedy ,greedy)
                                   (shadow ,shadow) (dirty ,dirty) (rom ,rom))
                        (:instance stories260k-fit03-an-uncancelled-working-service-clock-keeps-the-reference-owner
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (ghost ,ghost)
                                   (physical-wait ,wait) (winner 0) (rom ,rom))
                        (:instance s03-a-released-active-core-clock-without-clear-keeps-the-transmitter-idle
                                   (prior ,prior) (pins pin) (sampled ,sampled) (cursor ,cursor)
                                   (physical-wait ,wait) (winner 0))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input
                                   (prior ,prior) (pins pin) (common ,common))
                        (:instance s03-the-related-intake-memory-has-a-valid-saved-schedule-cursor
                                   (prior ,rtl-next) (rom ,rom) (sampled ,ref-next)
                                   (greedy (mv-nth 0 (acl2::tp-engine ,rom ,greedy)))
                                   (shadow (car ,cache)) (dirty (cadr ,cache)))
                        s03-intake-cursor-age-is-natural-with-time-left-in-either-slot)
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p
                                               car-cons cdr-cons (:e <) (:e equal) (:e member-equal) (:e bitp))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-fetch-or-wait-pin-derives-its-header-and-advances-the-intake-frame
         (implies (and ,@base)
           (and ,@header (not (mv-nth 2 ,ts-step)) ,@frame-goals))
         :hints (("Goal"
                  :use (s03-a-related-intake-frame-supplies-the-physical-header-and-cancel
                        s03-a-released-related-intake-clock-carries-the-frame-into-its-next-age
                        s03-an-intake-successor-keeps-the-related-command-and-parser-state
                        s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,sampled)))
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-trained-work-edge
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
