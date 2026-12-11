(in-package "SV")
(include-book "source-sampled-head-sampler-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-reusable-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-cache-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-commit-to-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-head-sampler-complete"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reusable-terminal-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-related-head-starts-at-a-natural-physical-clock
  (implies (s03-related-sampled-head-entry-p source edge ghost sampled cursor pos ram)
    (natp edge))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-sampled-head-entry-p) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-natural-clock-after-all-head-clocks-is-natural
  (implies (natp edge) (natp (+ edge 266240)))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (cursor '(cadddr (cddddr frame)))
       (dirty '(caddr (cddddr frame)))
       (tape `(acl2::tp-get :tape ,sampled))
       (fresh `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos)
                 (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (head '(append clear macs))
       (after-head `(s03-source-and-reference-state-after-clocks ,head ,prior ,edge ,ghost ,rom ,sampled))
       (h-source `(car ,after-head)) (h-edge `(cadr ,after-head)) (h-ghost `(caddr ,after-head)) (h-ref `(cadddr ,after-head))
       (h-cursor `(cadddr (s03-run-active-sampler-command-history ,head ,prior ,edge ,rom ,sampled ,cursor)))
       (split `(acl2::s03-split-released-slot-pins 3137 pins ,h-edge ,rom ,h-ref))
       (sampling `(mv-nth 0 ,split)) (rest `(mv-nth 1 ,split)) (last `(car ,rest))
       (before-last `(s03-source-and-reference-state-after-clocks ,sampling ,h-source ,h-edge ,h-ghost ,rom ,h-ref))
       (s-source `(car ,before-last)) (s-edge `(cadr ,before-last))
       (s-ghost `(caddr ,before-last)) (s-ref `(cadddr ,before-last))
       (s-cursor `(cadddr (s03-run-active-sampler-command-history ,sampling ,h-source ,h-edge ,rom ,h-ref ,h-cursor)))
       (interrupt `(or (equal (car ,last) 0) (acl2::s03-sampled-reference-receives-clear-p ,s-ref)))
       (commit-clock `(s03-observe-sampled-source-edge ,s-source ,last ,s-edge ,s-ghost))
       (commit-cycle `(acl2::ts-cycle ,last ,s-edge ,rom ,s-ref))
       (reply-source `(mv-nth 0 ,commit-clock))
       (reply-ghost `(mv-nth 2 ,commit-clock))
       (reply-ref `(mv-nth 0 ,commit-cycle))
       (reply-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,s-source) ,s-cursor
                       (s03-reference-transmit-word (s03-transmit-command
                         (mv-nth 1 (s03-trained-work-edge ,s-source ,last))))))
       (base `((s03-sampled-pc98-handoff-ready-p frame pos tail marks)
               (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos actual-input-ram)
               (s03-physical-normalization-matches-reference-p ,prior ,fresh ,tape)
               (subsetp-equal ,dirty acl2::*m5d-head-writes*)
               (true-listp ,tape) (equal pos (1- (len ,tape)))
               (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head ,edge ,rom ,sampled)
               (acl2::tp-pins-p pins)))
       (head-use `(:instance stories260k-fit03-the-released-related-head-enters-the-complete-active-sampler-relation
                              (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                              (cursor ,cursor) (ram actual-input-ram)))
       (continuing `((consp ,rest) (not ,interrupt)))
       (full `(append ,head (append ,sampling (list ,last))))
       (match `(s03-source-and-reference-clocks-agree-p ,full ,prior ,edge ,ghost ,rom ,sampled))
       (reply `(s03-reusable-sampled-reply-p ,reply-source ,reply-ghost ,reply-ref ,reply-cursor ,rom))
       (safety `((s03-saved-exponential-response-is-safe-p ,prior) (acl2::m5dp-token-list-p ,tape)))
       (head-facts `((natp ,h-edge) (natp ,edge)
                     (acl2::tp-pins-p ,sampling) (equal (len ,sampling) 3137)
                     (acl2::tp-pins-p (list ,last)) (equal (car ,last) 1)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,sampling ,h-edge ,rom ,h-ref)
                     (not (acl2::s03-sampled-reference-receives-clear-p ,s-ref))
                     (s03-related-active-sampler-state-p ,h-source ,h-edge ,h-ghost ,h-ref ,h-cursor)
                     (s03-related-active-sampler-state-p ,s-source ,s-edge ,s-ghost ,s-ref ,s-cursor)
                     (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,h-source)) 3138)
                     (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,s-source)) 1))))
    `(progn
       (local (defthmd s03-an-actual-released-head-and-sampler-boundary-provides-the-terminal-inputs
         (implies (and ,@base ,@continuing)
           (and ,@head-facts (equal (append ,sampling ,rest) pins) (acl2::tp-pins-p (cdr ,rest))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-actual-sampler-prefix-from-pc98-splits-at-the-interruption-or-last-pin
                        (:instance s03-the-related-head-starts-at-a-natural-physical-clock
                                   (source ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (cursor ,cursor) (ram actual-input-ram))
                        (:instance s03-the-natural-clock-after-all-head-clocks-is-natural (edge ,edge))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (prior ,prior) (edge ,edge) (ghost ,ghost) (rom ,rom) (reference ,sampled))
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins ,rest))
                        ,head-use)
                  :in-theory (union-theories '(acl2::len-of-append (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-actual-terminal-sampler-has-the-safe-core-and-cache-for-a-reusable-reply
         (implies (and ,@base ,@head-facts ,@safety (bitp (cadr ,last))) ,reply)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-complete-released-head-hands-off-the-physical-cache-and-its-fresh-reference-meaning
                                   (input-ram actual-input-ram))
                        (:instance stories260k-fit03-the-preterminal-sampler-handoff-retains-its-reusable-physical-and-reference-cache
                                   (pins ,sampling) (prior ,h-source) (edge ,h-edge) (ghost ,h-ghost)
                                   (sampled ,h-ref) (cursor ,h-cursor))
                        (:instance stories260k-fit03-the-released-related-head-enters-sampling-with-the-actual-parked-core-safe
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled) (cursor ,cursor) (ram actual-input-ram))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (prior ,prior) (edge ,edge) (ghost ,ghost) (rom ,rom) (reference ,sampled))
                        (:instance stories260k-fit03-the-related-released-preterminal-sampler-keeps-the-actual-parked-core-safe
                                   (pins ,sampling) (prior ,h-source) (edge ,h-edge) (ghost ,h-ghost)
                                   (sampled ,h-ref) (cursor ,h-cursor))
                        (:instance stories260k-fit03-the-related-sampled-commit-restores-the-reusable-service-reply
                                   (pins ,last) (prior ,s-source) (edge ,s-edge) (ghost ,s-ghost)
                                   (sampled ,s-ref) (cursor ,s-cursor))
                        ,head-use)
                  :in-theory (union-theories '((:e acl2::stories260k-fixed-rom) (:e <)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-actual-released-head-and-sampler-from-pc98-match-and-return-to-reusable-service
         (implies (and ,@base ,@continuing ,@safety)
           (and (equal (append ,sampling ,rest) pins) (acl2::tp-pins-p (cdr ,rest)) ,match ,reply))
         :hints (("Goal"
                  :use (s03-an-actual-released-head-and-sampler-boundary-provides-the-terminal-inputs
                        stories260k-fit03-the-actual-released-sampler-from-pc98-matches-through-commit-and-enters-its-reply
                        s03-the-actual-terminal-sampler-has-the-safe-core-and-cache-for-a-reusable-reply
                        (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins ,rest)))
                  :in-theory (union-theories '(acl2::tp-pins-p (:e bitp) car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
