(in-package "SV")
(include-book "source-sampled-head-coordinate-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-owner-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-observer-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-engine-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-related-live-head-observer-state-p (prior pos ghost reference tx-cursor)
  (and (s03-synchronized-head-clocks-p (s03-head-saved-cursor prior) (acl2::stories260k-fixed-rom) pos reference)
       (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
       (s03-head-command-state-p prior reference tx-cursor)
       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
       (equal (car ghost) (acl2::tp-get :owner reference))
       (consp (acl2::tp-get :plan reference)) (not (acl2::tp-get :tx reference))))

(local (defthmd s03-a-live-head-clock-has-a-positive-budget-and-its-busy-flag-set
  (implies (s03-head-live-cursor-p cursor)
    (and (equal (car cursor) 1) (<= 1 (s03-head-clocks-left cursor))))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left
                                     unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-quiet-head-service-gates-imply-the-released-core-contacts
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (s03-released-head-has-only-core-and-score-work-p pre)
      (s03-head-reset-released-and-not-cancelled-p pre)))
  :hints (("Goal"
           :use s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
           :in-theory (union-theories '(s03-released-head-has-only-core-and-score-work-p
                                        s03-head-reset-released-and-not-cancelled-p s03-measured-paths s260-pin
                                        s03-head-contact cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom '(acl2::stories260k-fixed-rom))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (cursor '(s03-head-saved-cursor prior))
       (left `(s03-head-clocks-left ,cursor))
       (obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (next `(mv-nth 0 ,obs))
       (owner `(mv-nth 2 ,obs))
       (cycle `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (tx-after `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                    (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference)))))
    `(progn
       (local (defthmd s03-a-related-head-observer-clock-has-physical-release-and-the-real-successor
         (implies (and ,@base)
           (and (s03-head-reset-released-and-not-cancelled-p ,pre)
                (equal ,next (mv-nth 0 (s03-work-edge ,env)))
                (equal ,next (mv-nth 0 (s03-configured-source-edge prior pin ,common)))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-released-head-observer-has-only-core-and-score-side-effects-and-idle-uart
                                   (sampled reference))
                        (:instance s03-quiet-head-service-gates-imply-the-released-core-contacts (env ,env))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin) (common ,common))
                        (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                                               s03-trained-work-edge acl2::tp-pins-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-head-command-singleton-gives-the-real-saved-transmit-cursor-and-idle-phase
         (implies (and ,@base)
           (and (s03-head-command-state-p ,next ,cycle ,tx-after)
                (implies (< 1 ,left) (equal (car (s03-service-sampler-state ,next)) 0))))
         :hints (("Goal"
                  :use (s03-a-related-head-observer-clock-has-physical-release-and-the-real-successor
                        (:instance s03-a-live-head-clock-has-a-positive-budget-and-its-busy-flag-set (cursor ,cursor))
                        (:instance stories260k-fit03-every-related-live-head-prefix-releases-each-source-clock-and-preserves-the-command-state
                                   (pins (list pin)))
                        (:instance stories260k-fit03-every-binary-released-head-prefix-keeps-the-physical-tape-and-arms-the-sampler-only-at-the-end
                                   (pins (list pin)) (probe 0)))
                  :expand ((s03-run-active-sampler-command-history (list pin) prior edge ,rom reference tx-cursor)
                           (:free (rest at last tx) (s03-run-active-sampler-command-history nil rest at ,rom last tx))
                           (s03-run-measured-head-score-clocks (list pin) prior ,common)
                           (:free (saved) (s03-run-measured-head-score-clocks nil saved ,common))
                           (s03-service-state-after-pins (list pin) prior ,common)
                           (:free (saved) (s03-service-state-after-pins nil saved ,common))
                           (acl2::s03-reference-live-head-prefix-p (list pin) edge ,rom reference)
                           (:free (at last) (acl2::s03-reference-live-head-prefix-p nil at ,rom last)))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                                               s03-trained-work-edge len endp car-cons cdr-cons cons-equal
                                               (:e len) (:e equal) (:e <) (:e unsigned-byte-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-head-clock-preserves-the-paired-observer-state-until-arithmetic-finishes
         (implies (and ,@base)
           (and (s03-head-reset-released-and-not-cancelled-p ,pre)
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,next)) (1- ,left))
                (implies (< 1 ,left) (s03-related-live-head-observer-state-p ,next pos ,owner ,cycle ,tx-after))))
         :hints (("Goal"
                  :use (s03-a-related-head-observer-clock-has-physical-release-and-the-real-successor
                        s03-the-related-head-command-singleton-gives-the-real-saved-transmit-cursor-and-idle-phase
                        (:instance stories260k-fit03-a-released-related-source-and-reference-head-clock-advances-both-coordinates-together
                                   (pins pin) (common ,common) (rom ,rom))
                        (:instance acl2::s03-one-released-reference-head-clock-preserves-its-schedule-and-decrements-the-combined-budget
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance acl2::s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference))
                        (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::s reference) (acl2::field :owner))
                        (:instance stories260k-fit03-a-released-physical-head-clock-keeps-the-observer-request-owner (pins pin))
                        ,@(loop$ for engine in '(:divider :root) collect
                            `(:instance stories260k-fit03-each-released-head-clock-frames-the-typed-idle-divider-and-root-registers
                                        (pins pin) (common ,common) (engine ,engine))))
                  :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-synchronized-head-clocks-p
                                               s03-trained-work-edge acl2::s03-reference-head-clocks-left
                                               acl2::s03-reference-logit-clocks-left (:e member-equal) (:e binary-+) (:e equal)
                                               (:e binary-*) (:e unary--) (:e consp) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
