(in-package "SV")
(include-book "source-sampled-head-command-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-parser-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-working-tape-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-receiver-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-transmit-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-head-packet-header-exposes-busy-done-and-the-measured-wait
  (and (equal (nth 9 (s03-measured-paths *s03-packet-inputs* pre)) (s260-pin "wait_clocks" pre))
       (implies (s03-physical-packet-header-state-p pre partial wait length 1 0 0 0)
         (and (equal (s260-pin "core_busy" pre) 1)
              (equal (s260-pin "sample_busy" pre) 0)
              (equal (s260-pin "done" pre) 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-measured-paths s260-pin
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-head-tape-and-cache-counts-fit-the-parser-input-words
  (implies (and (s03-service-command-state-matches-reference-p prior sampled)
                (<= (len (acl2::tp-get :tape sampled)) 128)
                (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled))))
    (and (unsigned-byte-p 8 (len (acl2::tp-get :tape sampled)))
         (unsigned-byte-p 8 (nth 6 (s03-saved-parser-and-counters prior)))
         (unsigned-byte-p 8 (nth 7 (s03-saved-parser-and-counters prior)))))
  :hints (("Goal"
           :in-theory (enable s03-service-command-state-matches-reference-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-busy-head-before-completion-has-no-reply-without-clear
  (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
    (equal (nth 5 (s03-reference-packet-command-effects packet length 1 0 0 0)) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-live-head-and-working-cursors-have-the-same-busy-word
  (implies (s03-head-live-cursor-p (s03-head-saved-cursor prior))
    (equal (car (s03-pre-head-saved-cursor prior)) 1))
  :hints (("Goal"
           :use s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
           :in-theory (enable s03-head-live-cursor-p)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (env `(s03-source-edge-environment prior pin ,common))
       (work `(s03-work-edge ,env))
       (work-pre `(mv-nth 1 ,work))
       (cfg `(s03-configured-source-edge prior pin ,common))
       (pre `(mv-nth 1 ,cfg))
       (next `(mv-nth 0 ,cfg))
       (reference `(mv-nth 0 (acl2::ts-cycle pin edge ,rom sampled)))
       (tape '(acl2::tp-get :tape sampled))
       (partial '(acl2::tp-get :partial sampled))
       (wait `(s260-pin "wait_clocks" ,pre))
       (ref-wait '(acl2::tp-get :wait sampled))
       (packet `(mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled)) ,partial ,ref-wait)))
       (after-tx `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                    (s03-reference-transmit-word (s03-transmit-command ,work-pre))))
       (base `((equal (car pin) 1) (bitp (cadr pin))
               (s03-head-live-cursor-p (s03-head-saved-cursor prior))
               (equal (car (s03-service-sampler-state prior)) 0)
               (s03-service-command-state-matches-reference-p prior sampled)
               (s03-saved-parser-fields-defined-p prior)
               (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
               (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
               (<= (len ,tape) 128)
               (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled)))
               (acl2::s03-reference-settings-deadline-p sampled)
               (consp (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))))
       (header `((s03-physical-packet-header-state-p ,pre ,partial ,wait (len ,tape) 1 0 0 0)
                 (implies (equal (cadr ,partial) 3) (equal ,wait ,ref-wait))
                 (s03-parser-inputs-defined-at-clock-p ,pre))))
    `(progn
       (local (defthmd s03-the-released-score-head-has-the-related-physical-packet-header
         (implies (and ,@base)
           (and ,@header))
         :hints (("Goal"
                  :use (s03-the-live-head-and-working-cursors-have-the-same-busy-word
                        stories260k-fit03-the-released-working-clock-derives-its-parser-header-from-related-saved-state
                        (:instance s03-a-head-packet-header-exposes-busy-done-and-the-measured-wait
                                   (pre ,pre) (partial ,partial)
                                   (wait (nth 9 (s03-measured-paths *s03-packet-inputs* ,pre)))
                                   (length (len ,tape)))
                        s03-the-head-tape-and-cache-counts-fit-the-parser-input-words
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (pins pin) (common ,common) (cursor tx-cursor) (tx nil)))
                  :in-theory (union-theories '(acl2::s03-reference-settings-deadline-p
                                               s03-service-command-state-matches-reference-p
                                               car-cons (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-released-score-head-keeps-the-serializer-idle-on-the-observed-clock
         (implies (and ,@base ,@header)
           (and (s03-saved-transmit-state-matches-reference-p ,next ,after-tx nil)
                (equal (s260-pin "uart_tx" (mv-nth 2 ,work)) 1)))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                                   (pins pin) (common ,common) (partial ,partial) (physical-wait ,wait)
                                   (reference-wait ,ref-wait) (length (len ,tape))
                                   (core-busy 1) (sampler-busy 0) (done 0) (winner 0))
                        (:instance s03-a-busy-head-before-completion-has-no-reply-without-clear
                                   (packet ,packet) (length (len ,tape)))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths *s03-packet-output-paths*) (env ,env))
                        (:instance s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                                   (pins pin) (common ,common) (cursor tx-cursor))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input
                                   (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-service-command-state-matches-reference-p
                                               acl2::s03-sampled-reference-receives-clear-p
                                               (:e s03-known-measured-paths-p) (:e bitp) (:e equal) (:e acl2::tp-tx-pin))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-relations-for-the-score-head-clock-compose-in-the-actual-command-successor
         (implies (and ,@base ,@header)
           (and (s03-service-command-state-matches-reference-p ,next ,reference)
                (s03-saved-parser-fields-defined-p ,next)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))
                (acl2::s03-reference-settings-deadline-p ,reference)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-released-working-clock-maintains-the-related-defined-parser-and-settings-deadline
                                   (rom ,rom))
                        (:instance stories260k-fit03-the-physical-cached-and-tape-length-counters-retain-the-reference-lengths-during-work
                                   (rom ,rom) (physical-wait ,wait))
                        (:instance stories260k-fit03-a-related-released-score-head-clock-preserves-the-saved-tape-and-generator-through-the-last-score
                                   (pins pin) (cursor tx-cursor))
                        (:instance s03-a-released-pin-preserves-source-and-reference-receiver-alignment-during-every-command
                                   (rom ,rom) (pins pin) (common ,common))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common))
                        ,@(loop$ for field in '(:tape :seed :rng) collect
                            `(:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                        (acl2::pins pin) (acl2::s sampled) (acl2::edge edge) (acl2::rom ,rom)
                                        (acl2::field ,field))))
                  :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                               (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-related-head-pin-preserves-command-state-and-idle-uart-through-score-retirement
         (implies (and ,@base)
           (and ,@header
                (s03-head-reset-released-and-not-cancelled-p ,work-pre)
                (s03-service-command-state-matches-reference-p ,next ,reference)
                (s03-saved-parser-fields-defined-p ,next)
                (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator ,next))
                (acl2::s03-reference-settings-deadline-p ,reference)
                (s03-saved-transmit-state-matches-reference-p ,next ,after-tx (acl2::tp-get :tx ,reference))
                (equal (s260-pin "uart_tx" (mv-nth 2 ,work)) 1)))
         :hints (("Goal"
                  :use (s03-the-released-score-head-has-the-related-physical-packet-header
                        s03-the-released-score-head-keeps-the-serializer-idle-on-the-observed-clock
                        s03-the-relations-for-the-score-head-clock-compose-in-the-actual-command-successor
                        (:instance stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
                                   (reference sampled) (cursor tx-cursor))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input
                                   (pins pin) (common ,common))
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                                   (env ,env))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(s03-head-reset-released-and-not-cancelled-p
                                               s03-head-contact s03-measured-paths s260-pin
                                               car-cons cdr-cons cons-equal (:e endp) (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
