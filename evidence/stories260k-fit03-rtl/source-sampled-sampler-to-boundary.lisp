(in-package "SV")
(include-book "source-sampled-sampler-preterminal-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-phase-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-binary-phase-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-related-sampler-has-a-positive-integer-clock-budget
  (b* ((saved (s03-service-sampler-state prior))
       (left (s03-saved-local-sampler-clock-budget saved)))
    (implies (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
      (and (natp edge) (posp left) (natp (1- left)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-reference-sampler-timing-budget-identifies-the-terminal-row
                            (acl2::s sampled)))
           :in-theory (e/d (s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p)
                           (s03-saved-local-sampler-clock-budget s03-service-sampler-state acl2::tp-get
                            acl2::s03-reference-sampler-clocks-left acl2::s03-reference-sampler-timing-ready-p))
           :do-not-induct t))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (left '(s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       (budget `(1- ,left))
       (split `(acl2::s03-split-released-slot-pins ,budget pins edge ,rom sampled))
       (prefix `(mv-nth 0 ,split)) (rest `(mv-nth 1 ,split))
       (states `(s03-source-and-reference-state-after-clocks ,prefix prior edge ghost ,rom sampled))
       (source `(car ,states)) (at `(cadr ,states)) (owner `(caddr ,states)) (ref `(cadddr ,states))
       (tx `(nth 3 (s03-run-active-sampler-command-history ,prefix prior edge ,rom sampled cursor)))
       (frame `(list ,source ,at ,owner ,ref nil nil nil ,tx))
       (pin `(car ,rest))
       (interrupt `(or (equal (car ,pin) 0) (acl2::s03-sampled-reference-receives-clear-p ,ref)))
       (base '((acl2::tp-pins-p pins) (s03-related-active-sampler-state-p prior edge ghost sampled cursor)))
       (split-facts `((true-listp ,prefix) (equal (append ,prefix ,rest) pins)
                      (acl2::tp-pins-p ,prefix) (acl2::tp-pins-p ,rest)
                      (<= (len ,prefix) ,budget)
                      (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,prefix edge ,rom sampled)))
       (match `(s03-source-and-reference-clocks-agree-p ,prefix prior edge ghost ,rom sampled))
       (boundary `(s03-related-active-sampler-state-p ,source ,at ,owner ,ref ,tx))
       (remaining `(s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,source))))
    `(progn
       (local (defthmd s03-the-released-preterminal-part-of-any-binary-sampler-history-matches-through-the-real-boundary
         (implies (and ,@base)
           (and ,@split-facts ,match ,boundary (equal ,remaining (- ,left (len ,prefix)))))
         :hints (("Goal"
                  :use (s03-a-related-sampler-has-a-positive-integer-clock-budget
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget ,budget) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::reference sampled))
                        (:instance stories260k-fit03-every-related-uncancelled-sampler-prefix-matches-all-observed-records-before-commit
                                   (pins ,prefix)))
                  :in-theory (union-theories '(nfix natp (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-actual-interruption-following-a-related-sampler-prefix-matches-and-parks-the-service
         (implies (and ,@base (consp ,rest) ,interrupt)
           (and (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) prior edge ghost ,rom sampled)
                (s03-matched-pre-head-interruption-successor-p ,frame ,pin)))
         :hints (("Goal"
                  :use (s03-the-released-preterminal-part-of-any-binary-sampler-history-matches-through-the-real-boundary
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin
                                   (acl2::pins ,rest))
                        (:instance s03-a-live-head-or-active-sampler-state-supplies-the-general-clear-entry
                                   (prior ,source) (edge ,at) (reference ,ref) (cursor ,tx)
                                   (pos 0) (ghost ,owner))
                        (:instance stories260k-fit03-a-binary-reset-or-related-clear-matches-and-enters-the-parked-boundary
                                   (frame ,frame) (pin ,pin))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,prefix) (suffix (list ,pin)) (source prior) (reference sampled) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p (:e acl2::stories260k-fixed-rom)
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-binary-sampler-history-matches-up-to-exhaustion-interruption-or-the-final-crossing
         (implies (and ,@base)
           (and ,@split-facts ,match ,boundary
                (implies (consp ,rest)
                  (if ,interrupt
                      (and (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) prior edge ghost ,rom sampled)
                           (s03-matched-pre-head-interruption-successor-p ,frame ,pin))
                    (and (equal ,remaining 1) (equal (car ,pin) 1)
                         (acl2::tp-pins-p (list ,pin)))))))
         :hints (("Goal"
                  :use (s03-a-related-sampler-has-a-positive-integer-clock-budget
                        s03-the-released-preterminal-part-of-any-binary-sampler-history-matches-through-the-real-boundary
                        s03-the-actual-interruption-following-a-related-sampler-prefix-matches-and-parks-the-service
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin
                                   (acl2::pins ,rest))
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::pins pins) (acl2::budget ,budget) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::reference sampled))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,prefix) (reference sampled) (rom ,rom)))
                  :in-theory (union-theories '(acl2::tp-pins-p bitp nfix natp (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
