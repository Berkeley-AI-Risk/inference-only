(in-package "SV")
(include-book "source-sampled-head-clear-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-observer-state-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-to-related-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-concatenation-of-two-binary-pin-lists-is-binary
  (implies (and (acl2::tp-pins-p prefix) (acl2::tp-pins-p suffix))
    (acl2::tp-pins-p (append prefix suffix)))
  :hints (("Goal" :induct (append prefix suffix)
           :in-theory (enable acl2::tp-pins-p binary-append)))))

(local (defthmd s03-three-consecutive-pin-lists-associate-from-the-right
  (equal (append (append a b) c) (append a (append b c)))
  :hints (("Goal" :induct (append a b)
           :in-theory (union-theories '(binary-append endp car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-natural-clock-edge-advanced-by-a-pin-list-is-natural
  (implies (natp edge) (natp (+ edge (len prefix))))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (clear-split `(acl2::s03-split-released-slot-pins 4096 pins edge ,rom sampled))
       (clear `(mv-nth 0 ,clear-split)) (after-clear `(mv-nth 1 ,clear-split))
       (clear-result `(s03-source-and-reference-state-after-clocks ,clear prior edge ghost ,rom sampled))
       (c-source `(car ,clear-result)) (c-edge `(cadr ,clear-result))
       (c-ghost `(caddr ,clear-result)) (c-ref `(cadddr ,clear-result))
       (c-tx `(cadddr (s03-run-active-sampler-command-history ,clear prior edge ,rom sampled cursor)))
       (mac-split `(acl2::s03-split-released-slot-pins 262144 ,after-clear ,c-edge ,rom ,c-ref))
       (macs `(mv-nth 0 ,mac-split)) (rest `(mv-nth 1 ,mac-split))
       (head `(append ,clear ,macs))
       (head-result `(s03-source-and-reference-state-after-clocks ,head prior edge ghost ,rom sampled))
       (local-result `(s03-source-and-reference-state-after-clocks ,macs ,c-source ,c-edge ,c-ghost ,rom ,c-ref))
       (head-tx `(cadddr (s03-run-active-sampler-command-history ,head prior edge ,rom sampled cursor)))
       (mac-tx `(cadddr (s03-run-active-sampler-command-history ,macs ,c-source ,c-edge ,rom ,c-ref ,c-tx)))
       (interrupt `(car ,rest))
       (frame `(list (car ,head-result) (cadr ,head-result) (caddr ,head-result) (cadddr ,head-result) nil nil nil ,head-tx))
       (clear-frame `(list ,c-source ,c-edge ,c-ghost ,c-ref nil nil nil ,c-tx))
       (base '((s03-related-sampled-head-entry-p prior edge ghost sampled cursor pos ram) (acl2::tp-pins-p pins)))
       (mac-base `((equal (len ,clear) 4096)))
       (mac-facts `((true-listp ,clear) (true-listp ,macs) (<= (len ,macs) 262144)
                    (acl2::tp-pins-p ,head) (acl2::tp-pins-p ,rest) (equal (append ,head ,rest) pins)
                    (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled)
                    (s03-source-and-reference-clocks-agree-p ,head prior edge ghost ,rom sampled)))
       (head-clear-use `(:instance stories260k-fit03-every-binary-head-clear-history-matches-up-to-exhaustion-interruption-or-mac-entry
                                   (reference sampled)))
       (mac-use `(:instance stories260k-fit03-every-binary-mac-history-matches-up-to-exhaustion-interruption-or-retirement
                             (pins ,after-clear) (prior ,c-source) (edge ,c-edge) (ghost ,c-ghost)
                             (reference ,c-ref) (cursor ,c-tx)))
       (observe-clear `(:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,clear) (rom ,rom) (reference sampled))))
    `(progn
       (local (defthmd s03-the-clear-and-mac-phases-compose-at-the-observed-boundary
         (implies (and ,@base ,@mac-base)
           (and ,@mac-facts (equal ,head-result ,local-result) (equal ,head-tx ,mac-tx)))
         :hints (("Goal"
                  :use (,head-clear-use ,mac-use ,observe-clear
                        (:instance s03-a-natural-clock-edge-advanced-by-a-pin-list-is-natural (prefix ,clear))
                        (:instance s03-the-concatenation-of-two-binary-pin-lists-is-binary (prefix ,clear) (suffix ,macs))
                        (:instance acl2::s03-the-reference-release-condition-splits-at-any-history-boundary
                                   (acl2::prefix ,clear) (acl2::suffix ,macs) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,clear) (suffix ,macs) (source prior) (rom ,rom) (reference sampled))
                        (:instance s03-the-observer-state-from-consecutive-pin-histories-is-the-composed-successor
                                   (prefix ,clear) (suffix ,macs) (rom ,rom) (reference sampled))
                        (:instance s03-command-history-composes-at-the-measured-uart-successor
                                   (prefix ,clear) (suffix ,macs) (source prior) (rom ,rom) (reference sampled))
                        (:instance s03-the-observer-and-command-histories-end-at-the-same-physical-clock-boundary
                                   (pins ,clear) (source prior) (rom ,rom) (reference sampled)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p
                                               s03-three-consecutive-pin-lists-associate-from-the-right
                                               s03-a-natural-clock-edge-advanced-by-a-pin-list-is-natural
                                               (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-binary-head-history-matches-through-exhaustion-interruption-or-sampler-entry
         (implies (and ,@base)
           (if (equal (len ,clear) 4096)
               (and ,@mac-facts
                    (if (equal (len ,macs) 262144)
                        (and (s03-related-active-sampler-state-p (car ,head-result) (cadr ,head-result)
                                                                 (caddr ,head-result) (cadddr ,head-result) ,head-tx)
                             (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state (car ,head-result))) 3138))
                      (implies (consp ,rest)
                        (and (s03-source-and-reference-clocks-agree-p (append ,head (list ,interrupt)) prior edge ghost ,rom sampled)
                             (s03-matched-pre-head-interruption-successor-p ,frame ,interrupt)))))
             (and (equal (append ,clear ,after-clear) pins) (acl2::tp-pins-p ,after-clear)
                  (s03-source-and-reference-clocks-agree-p ,clear prior edge ghost ,rom sampled)
                  (implies (consp ,after-clear)
                    (and (s03-source-and-reference-clocks-agree-p (append ,clear (list (car ,after-clear))) prior edge ghost ,rom sampled)
                         (s03-matched-pre-head-interruption-successor-p ,clear-frame (car ,after-clear)))))))
         :hints (("Goal"
                  :use (,head-clear-use ,mac-use ,observe-clear
                        (:instance s03-a-natural-clock-edge-advanced-by-a-pin-list-is-natural (prefix ,clear))
                        s03-the-clear-and-mac-phases-compose-at-the-observed-boundary
                        (:instance stories260k-fit03-the-released-related-head-enters-the-complete-active-sampler-relation
                                   (clear ,clear) (macs ,macs))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,clear) (suffix (append ,macs (list ,interrupt))) (source prior)
                                   (rom ,rom) (reference sampled))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (rom ,rom) (reference sampled)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p
                                               s03-three-consecutive-pin-lists-associate-from-the-right
                                               s03-a-natural-clock-edge-advanced-by-a-pin-list-is-natural
                                               (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
