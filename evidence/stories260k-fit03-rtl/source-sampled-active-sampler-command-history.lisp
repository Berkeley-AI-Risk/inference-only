(in-package "SV")
(include-book "source-sampled-active-sampler-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-active-sampler-command-history-state-p (prior edge sampled cursor)
  (let ((saved (s03-service-sampler-state prior)))
    (and (natp edge)
         (equal (car (s03-head-saved-cursor prior)) 0)
         (s03-sampled-numeric-timing-cut-ready-p saved)
         (s03-service-command-state-matches-reference-p prior sampled)
         (s03-saved-parser-fields-defined-p prior)
         (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator prior))
         (s03-saved-transmit-state-matches-reference-p prior cursor nil)
         (<= (len (acl2::tp-get :tape sampled)) 128)
         (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled)))
         (acl2::s03-reference-settings-deadline-p sampled)
         (acl2::s03-reference-sampler-timing-ready-p sampled)
         (equal (acl2::s03-reference-sampler-clocks-left sampled)
                (s03-saved-local-sampler-clock-budget saved))
         (not (acl2::tp-get :plan sampled))
         (not (acl2::tp-get :tx sampled)))))

(defun s03-run-active-sampler-command-history (pins prior edge rom sampled cursor)
  (if (endp pins)
      (list prior edge sampled cursor)
    (b* ((pin (car pins))
         ((mv next & &) (s03-configured-source-edge prior pin (s260-source-configuration)))
         ((mv & pre &) (s03-trained-work-edge prior pin))
         ((mv reference-next & &) (acl2::ts-cycle pin edge rom sampled))
         (tx-next (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                     (s03-reference-transmit-word (s03-transmit-command pre)))))
      (s03-run-active-sampler-command-history (cdr pins) next (1+ edge) rom reference-next tx-next))))

(local (defthmd s03-an-active-reference-timing-phase-is-present-before-the-last-clock
  (implies (acl2::s03-reference-sampler-timing-ready-p sampled)
    (acl2::tp-get :phase sampled))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-successor-of-a-natural-sampler-edge-is-natural
  (implies (natp edge) (natp (1+ edge)))))

(local (defthmd s03-a-valid-command-history-state-steps-on-a-released-preterminal-pin
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-configured-source-edge prior pin common))
       (work-pre (mv-nth 1 (s03-trained-work-edge prior pin)))
       (reference-next (mv-nth 0 (acl2::ts-cycle pin edge rom sampled)))
       (tx-next (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                   (s03-reference-transmit-word (s03-transmit-command work-pre))))
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
    (implies (and (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (< 1 left) (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (s03-release-sampling-without-clear-p pre)
           (s03-active-sampler-command-history-state-p next (1+ edge) reference-next tx-next)
           (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state next)) (1- left)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-related-released-preterminal-sampler-pin-preserves-the-command-relations-and-synchronized-timing
                 s03-an-active-reference-timing-phase-is-present-before-the-last-clock
                 (:instance acl2::s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                            (acl2::s sampled))
                 (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                            (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :tape))
                 (:instance acl2::s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                            (acl2::pins pin) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :cached)))
           :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-trained-work-edge
                                        s03-the-successor-of-a-natural-sampler-edge-is-natural
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-preterminal-history-leaves-a-smaller-active-budget
  (implies (and (consp pins) (< (len pins) left))
    (and (< 1 left) (< (len (cdr pins)) (1- left))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
  (b* ((common (s260-source-configuration))
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       ((list source after-edge after-reference after-tx)
        (s03-run-active-sampler-command-history pins prior edge rom sampled cursor)))
    (implies (and (acl2::tp-pins-p pins) (< (len pins) left)
                  (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-released-uncleared-sampling-pin-prefix-p pins prior common)
           (equal source (s03-service-state-after-pins pins prior common))
           (s03-active-sampler-command-history-state-p source after-edge after-reference after-tx)
           (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state source))
                  (- left (len pins))))))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history pins prior edge rom sampled cursor)
           :in-theory (union-theories '(s03-run-active-sampler-command-history
                                        (:induction s03-run-active-sampler-command-history)
                                        s03-released-uncleared-sampling-pin-prefix-p s03-service-state-after-pins
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        acl2::tp-pins-p len endp atom car-cons cdr-cons
                                        (:e true-listp) (:e len) (:e zp) (:e endp)
                                        (:e equal) (:e binary-+) (:e unary--)
                                        associativity-of-+ acl2::fold-consts-in-+ acl2::unicity-of-0)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-valid-command-history-state-steps-on-a-released-preterminal-pin (pin (car pins)))
                 (:instance s03-a-nonempty-preterminal-history-leaves-a-smaller-active-budget
                            (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))))
           :do-not-induct t)))
