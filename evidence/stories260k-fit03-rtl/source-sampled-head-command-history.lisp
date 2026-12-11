(in-package "SV")
(include-book "source-sampled-head-service-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-live-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-head-command-state-p (prior reference tx-cursor)
  (and (s03-service-command-state-matches-reference-p prior reference)
       (s03-saved-parser-fields-defined-p prior)
       (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
       (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
       (<= (len (acl2::tp-get :tape reference)) 128)
       (unsigned-byte-p 8 (nfix (acl2::tp-get :cached reference)))
       (acl2::s03-reference-settings-deadline-p reference)))

(local (defthmd s03-a-live-head-cursor-has-its-physical-busy-bit-set
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-a-nonempty-bounded-head-prefix-leaves-a-shorter-bounded-tail
  (implies (and (consp pins) (<= (len pins) left) (consp (cdr pins)))
    (and (< 1 left) (<= (len (cdr pins)) (1- left))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-a-binary-head-history-has-a-typed-singleton-head
  (implies (and (consp pins) (acl2::tp-pins-p pins))
    (and (bitp (cadar pins)) (acl2::tp-pins-p (list (car pins)))))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(local (defthmd s03-an-empty-measured-head-prefix-keeps-the-state-and-is-released
  (implies (not (consp pins))
    (and (equal (mv-nth 0 (s03-run-measured-head-score-clocks pins prior common)) prior)
         (equal (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)) t)))
  :hints (("Goal"
           :expand ((s03-run-measured-head-score-clocks pins prior common))
           :in-theory (union-theories '(endp atom mv-nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-empty-command-prefix-keeps-both-states-and-the-uart-cursor
  (implies (not (consp pins))
    (equal (s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor)
           (list prior edge reference tx-cursor)))
  :hints (("Goal"
           :expand ((s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (cfg `(s03-configured-source-edge prior pin ,common))
       (work `(s03-trained-work-edge prior pin))
       (pre `(mv-nth 1 ,work))
       (next `(mv-nth 0 ,cfg))
       (ref `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (cursor '(s03-head-saved-cursor prior))
       (left `(s03-head-clocks-left ,cursor))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre)))))
    `(progn
       (local (defthmd s03-a-live-released-head-command-clock-holds-the-service-relation
         (implies (and (equal (car pin) 1) (bitp (cadr pin))
                       (s03-head-live-cursor-p ,cursor)
                       (equal (car (s03-service-sampler-state prior)) 0)
                       (s03-head-command-state-p prior reference tx-cursor)
                       (consp (acl2::tp-get :plan reference)) (not (acl2::tp-get :tx reference))
                       (not (acl2::s03-sampled-reference-receives-clear-p reference)))
           (and (s03-head-reset-released-and-not-cancelled-p ,pre)
                (s03-head-command-state-p ,next ,ref ,after)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-related-head-pin-preserves-command-state-and-idle-uart-through-score-retirement
                                   (sampled reference))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference))
                        (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s reference) (acl2::field :tape))
                        (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::state reference)))
                  :in-theory (union-theories '(s03-head-command-state-p s03-trained-work-edge (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-released-head-clock-with-more-work-keeps-the-live-cursor-and-idle-sampler
         (implies (and (acl2::tp-pins-p (list pin))
                       (s03-head-live-cursor-p ,cursor) (equal (s03-core-saved-fault prior) 0)
                       (s03-head-reset-released-and-not-cancelled-p ,pre)
                       (equal (car (s03-service-sampler-state prior)) 0) (< 1 ,left))
           (and (s03-head-live-cursor-p (s03-head-saved-cursor ,next))
                (equal (s03-core-saved-fault ,next) 0)
                (equal (car (s03-service-sampler-state ,next)) 0)
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,next)) (1- ,left))))
         :hints (("Goal"
                  :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                                   (cursor ,cursor))
                        (:instance stories260k-fit03-every-binary-released-head-prefix-keeps-the-physical-tape-and-arms-the-sampler-only-at-the-end
                                   (pins (list pin)) (probe 0))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (pins pin) (common ,common))
                        (:instance s03-a-live-head-cursor-has-its-physical-busy-bit-set (cursor ,cursor)))
                  :expand ((s03-run-measured-head-score-clocks (list pin) prior ,common)
                           (s03-run-measured-head-score-clocks nil (mv-nth 0 ,work) ,common)
                           (s03-run-measured-head-score-clocks nil ,next ,common)
                           (s03-service-state-after-pins (list pin) prior ,common)
                           (s03-service-state-after-pins nil ,next ,common))
                  :in-theory (union-theories '(s03-trained-work-edge s03-head-budget-and-score-count-correct-p
                                               len endp car-cons cdr-cons (:e len) (:e equal) (:e unsigned-byte-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))))))

(defthmd stories260k-fit03-every-related-live-head-prefix-releases-each-source-clock-and-preserves-the-command-state
  (b* ((rom (acl2::stories260k-fixed-rom))
       (common (s260-source-configuration))
       ((mv last & released) (s03-run-measured-head-score-clocks pins prior common))
       ((list source & after-reference after-cursor)
        (s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (acl2::tp-pins-p pins) (<= (len pins) (s03-head-clocks-left cursor))
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-head-command-state-p prior reference tx-cursor)
                  (acl2::s03-reference-live-head-prefix-p pins edge rom reference))
      (and released (equal last source)
           (s03-head-command-state-p source after-reference after-cursor))))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history
                     pins prior edge (acl2::stories260k-fixed-rom) reference tx-cursor)
           :in-theory (set-difference-theories
                        (union-theories '((:induction s03-run-active-sampler-command-history)
                                          s03-trained-work-edge
                                          s03-a-live-head-cursor-has-its-physical-busy-bit-set
                                          s03-an-empty-measured-head-prefix-keeps-the-state-and-is-released
                                          s03-an-empty-command-prefix-keeps-both-states-and-the-uart-cursor
                                          len endp atom car-cons cdr-cons
                                          (:e len) (:e endp) (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :expand ((s03-run-active-sampler-command-history
                      pins prior edge (acl2::stories260k-fixed-rom) reference tx-cursor)
                    (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))
                    (acl2::s03-reference-live-head-prefix-p pins edge (acl2::stories260k-fixed-rom) reference)
                    (acl2::tp-pins-p pins))
           :use ((:instance s03-a-live-released-head-command-clock-holds-the-service-relation (pin (car pins)))
                 (:instance s03-a-released-head-clock-with-more-work-keeps-the-live-cursor-and-idle-sampler
                            (pin (car pins)))
                 s03-a-binary-head-history-has-a-typed-singleton-head
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car pins)) (common (s260-source-configuration)))
                 (:instance s03-a-nonempty-bounded-head-prefix-leaves-a-shorter-bounded-tail
                            (left (s03-head-clocks-left (s03-head-saved-cursor prior)))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :expand ((s03-run-active-sampler-command-history
                      pins prior edge (acl2::stories260k-fixed-rom) reference tx-cursor)
                    (s03-run-measured-head-score-clocks pins prior (s260-source-configuration))))))
