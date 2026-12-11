(in-package "SV")
(include-book "source-sampled-normalized-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-initial-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-phase-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-history-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (split `(acl2::s03-split-released-slot-pins 4096 pins edge ,rom reference))
       (prefix `(mv-nth 0 ,split)) (rest `(mv-nth 1 ,split))
       (states `(s03-source-and-reference-state-after-clocks ,prefix prior edge ghost ,rom reference))
       (source `(car ,states)) (at `(cadr ,states)) (owner `(caddr ,states)) (ref `(cadddr ,states))
       (tx `(cadddr (s03-run-active-sampler-command-history ,prefix prior edge ,rom reference cursor)))
       (frame `(list ,source ,at ,owner ,ref nil nil nil ,tx))
       (pin `(car ,rest))
       (base `((s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
               (acl2::tp-pins-p pins)))
       (split-facts `((true-listp ,prefix) (acl2::tp-pins-p ,prefix) (acl2::tp-pins-p ,rest)
                      (equal (append ,prefix ,rest) pins) (<= (len ,prefix) 4096)
                      (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,prefix edge ,rom reference)))
       (matched `(s03-source-and-reference-clocks-agree-p ,prefix prior edge ghost ,rom reference))
       (boundary `(s03-related-head-clear-boundary-p ,source pos ,owner ,ref ,tx)))
    `(progn
       (local (defthmd s03-the-released-part-of-any-binary-head-clear-history-matches-and-reaches-its-actual-boundary
         (implies (and ,@base)
           (and ,@split-facts ,matched ,boundary
                (equal (acl2::s03-reference-logit-clear-clocks-left pos ,ref) (- 4096 (len ,prefix)))))
         :hints (("Goal"
                  :use ((:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget 4096) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::reference reference))
                        (:instance s03-a-related-head-entry-is-the-first-of-4096-released-logit-clear-clocks
                                   (sampled reference))
                        (:instance stories260k-fit03-every-released-related-logit-clear-prefix-matches-the-actual-records-and-advances-the-clear-budget
                                   (pins ,prefix)))
                  :in-theory (union-theories '((:e nfix) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-a-head-clear-prefix-that-stops-early-matches-its-first-interrupting-clock
         (implies (and ,@base (consp ,rest) (< (len ,prefix) 4096))
           (and (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) prior edge ghost ,rom reference)
                (s03-matched-pre-head-interruption-successor-p ,frame ,pin)))
         :hints (("Goal"
                  :use (s03-the-released-part-of-any-binary-head-clear-history-matches-and-reaches-its-actual-boundary
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget 4096) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::reference reference))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,prefix) (rom ,rom))
                        (:instance s03-a-live-head-or-active-sampler-state-supplies-the-general-clear-entry
                                   (prior ,source) (edge ,at) (ghost ,owner) (reference ,ref) (cursor ,tx))
                        (:instance stories260k-fit03-a-binary-reset-or-related-clear-matches-and-enters-the-parked-boundary
                                   (frame ,frame) (pin ,pin))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,prefix) (suffix (list ,pin)) (source prior) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-related-head-clear-boundary-p
                                               car-cons cdr-cons (:e nfix) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-binary-head-clear-history-matches-up-to-exhaustion-interruption-or-mac-entry
         (implies (and ,@base)
           (and ,@split-facts ,matched
                (if (equal (len ,prefix) 4096)
                    (and (s03-related-mac-clock-state-p ,source pos ,owner ,ref ,tx)
                         (equal (s03-head-clocks-left (s03-head-saved-cursor ,source)) 262144))
                  (implies (consp ,rest)
                    (and (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) prior edge ghost ,rom reference)
                         (s03-matched-pre-head-interruption-successor-p ,frame ,pin))))))
         :hints (("Goal"
                  :use (s03-the-released-part-of-any-binary-head-clear-history-matches-and-reaches-its-actual-boundary
                        s03-a-head-clear-prefix-that-stops-early-matches-its-first-interrupting-clock
                        (:instance stories260k-fit03-every-released-clear-phase-from-the-related-normalized-state-establishes-the-full-mac-invariant
                                   (clear ,prefix)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
