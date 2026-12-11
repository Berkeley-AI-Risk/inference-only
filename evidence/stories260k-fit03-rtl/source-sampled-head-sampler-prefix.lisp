(in-package "SV")
(include-book "source-sampled-head-history-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-reusable-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-cache-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-commit-to-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-sampler-of-3138-clocks-with-one-left-has-consumed-3137
  (implies (and (natp count) (equal (- 3138 count) 1))
    (equal count 3137))
  :rule-classes nil))

(local (defthmd s03-the-fourth-command-history-field-is-the-saved-uart-cursor
  (equal (nth 3 result) (cadddr result))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-related-head-starts-at-a-natural-physical-clock
  (implies (s03-related-sampled-head-entry-p source edge ghost sampled cursor pos ram)
    (natp edge))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-sampled-head-entry-p) (theory 'minimal-theory))
           :do-not-induct t))))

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
       (s-frame `(list ,s-source ,s-edge ,s-ghost ,s-ref nil nil nil ,s-cursor))
       (interrupt `(or (equal (car ,last) 0) (acl2::s03-sampled-reference-receives-clear-p ,s-ref)))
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
       (split-use `(:instance stories260k-fit03-every-binary-sampler-history-matches-up-to-exhaustion-interruption-or-the-final-crossing
                               (prior ,h-source) (edge ,h-edge) (ghost ,h-ghost) (sampled ,h-ref) (cursor ,h-cursor)))
       (sampler-prefix `(s03-source-and-reference-clocks-agree-p ,sampling ,h-source ,h-edge ,h-ghost ,rom ,h-ref)))
    `(progn
       (defthmd stories260k-fit03-the-actual-sampler-prefix-from-pc98-splits-at-the-interruption-or-last-pin
         (implies (and ,@base)
           (and (true-listp ,sampling) (acl2::tp-pins-p ,sampling) (acl2::tp-pins-p ,rest)
                (equal (append ,sampling ,rest) pins)
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,sampling ,h-edge ,rom ,h-ref)
                ,sampler-prefix
                (s03-related-active-sampler-state-p ,s-source ,s-edge ,s-ghost ,s-ref ,s-cursor)
                (implies (consp ,rest)
                  (if ,interrupt
                      (and (s03-source-and-reference-clocks-agree-p (append ,sampling (list ,last))
                                                                   ,h-source ,h-edge ,h-ghost ,rom ,h-ref)
                           (s03-matched-pre-head-interruption-successor-p ,s-frame ,last))
                    (and (equal (len ,sampling) 3137)
                         (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,s-source)) 1)
                         (equal (car ,last) 1) (acl2::tp-pins-p (list ,last)))))))
         :hints (("Goal"
                  :use ((:instance s03-the-related-head-starts-at-a-natural-physical-clock
                                   (source ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled)
                                   (cursor ,cursor) (ram actual-input-ram))
                        ,head-use ,split-use
                        (:instance stories260k-fit03-every-related-uncancelled-sampler-prefix-matches-all-observed-records-before-commit
                                   (pins ,sampling) (prior ,h-source) (edge ,h-edge) (ghost ,h-ghost)
                                   (sampled ,h-ref) (cursor ,h-cursor))
                        (:instance s03-a-sampler-of-3138-clocks-with-one-left-has-consumed-3137 (count (len ,sampling)))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (prior ,prior) (edge ,edge) (ghost ,ghost) (rom ,rom) (reference ,sampled)))
                  :in-theory (union-theories '((:e acl2::stories260k-fixed-rom) s03-the-fourth-command-history-field-is-the-saved-uart-cursor
                                               (:type-prescription len)
                                               (:e nfix) (:e unary--) (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
