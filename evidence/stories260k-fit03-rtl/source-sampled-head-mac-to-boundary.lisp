(in-package "SV")
(include-book "source-sampled-head-mac-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-phase-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-related-mac-state-has-a-natural-remaining-budget
  (implies (s03-related-mac-clock-state-p prior pos ghost reference cursor)
    (natp (s03-head-clocks-left (s03-head-saved-cursor prior))))
  :hints (("Goal"
           :in-theory (e/d (s03-related-mac-clock-state-p s03-related-live-head-observer-state-p
                            s03-synchronized-head-clocks-p s03-head-live-cursor-p s03-head-clocks-left
                            unsigned-byte-p integer-range-p natp)
                           (s03-head-saved-cursor acl2::tp-get))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (left '(s03-head-clocks-left (s03-head-saved-cursor prior)))
       (split `(acl2::s03-split-released-slot-pins ,left pins edge ,rom reference))
       (prefix `(mv-nth 0 ,split)) (rest `(mv-nth 1 ,split))
       (states `(s03-source-and-reference-state-after-clocks ,prefix prior edge ghost ,rom reference))
       (source `(car ,states)) (at `(cadr ,states)) (owner `(caddr ,states)) (ref `(cadddr ,states))
       (tx `(cadddr (s03-run-active-sampler-command-history ,prefix prior edge ,rom reference cursor)))
       (frame `(list ,source ,at ,owner ,ref nil nil nil ,tx))
       (pin `(car ,rest))
       (base '((natp edge) (acl2::tp-pins-p pins) (s03-related-mac-clock-state-p prior pos ghost reference cursor)))
       (split-facts `((true-listp ,prefix) (acl2::tp-pins-p ,prefix) (acl2::tp-pins-p ,rest)
                      (equal (append ,prefix ,rest) pins) (<= (len ,prefix) ,left)
                      (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,prefix edge ,rom reference)))
       (matched `(s03-source-and-reference-clocks-agree-p ,prefix prior edge ghost ,rom reference))
       (boundary `(s03-related-mac-clock-state-p ,source pos ,owner ,ref ,tx))
       (early `(< (len ,prefix) ,left))
       (stopped `(and (consp ,rest) ,early))
       (interrupt `(and (acl2::tp-pins-p (list ,pin))
                        (or (equal (car ,pin) 0) (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(progn
       (local (defthmd s03-the-binary-released-mac-prefix-matches-and-tracks-the-physical-budget
         (implies (and ,@base)
           (and ,@split-facts ,matched
                (equal ,at (+ edge (len ,prefix)))
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,source)) (- ,left (len ,prefix)))
                (implies ,early ,boundary)
                (implies ,stopped ,interrupt)))
         :hints (("Goal"
                  :use (s03-a-related-mac-state-has-a-natural-remaining-budget
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget ,left) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::reference reference))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,prefix) (rom ,rom))
                        (:instance stories260k-fit03-every-released-related-mac-prefix-matches-the-actual-service-records-up-to-and-including-retirement
                                   (pins ,prefix)))
                  :in-theory (union-theories '(nfix natp (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-binary-mac-history-matches-up-to-exhaustion-interruption-or-retirement
         (implies (and ,@base)
           (and ,@split-facts ,matched
                (equal ,at (+ edge (len ,prefix)))
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,source)) (- ,left (len ,prefix)))
                (implies ,early ,boundary)
                (implies ,stopped
                  (and (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) prior edge ghost ,rom reference)
                       (s03-matched-pre-head-interruption-successor-p ,frame ,pin)))))
         :hints (("Goal"
                  :use (s03-the-binary-released-mac-prefix-matches-and-tracks-the-physical-budget
                        (:instance s03-a-live-head-or-active-sampler-state-supplies-the-general-clear-entry
                                   (prior ,source) (edge ,at) (ghost ,owner) (reference ,ref) (cursor ,tx))
                        (:instance stories260k-fit03-a-binary-reset-or-related-clear-matches-and-enters-the-parked-boundary
                                   (frame ,frame) (pin ,pin))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,prefix) (suffix (list ,pin)) (source prior) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-mac-clock-state-p car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
