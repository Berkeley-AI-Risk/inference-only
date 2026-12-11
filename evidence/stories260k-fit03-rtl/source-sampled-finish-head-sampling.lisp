(in-package "SV")
(include-book "source-sampled-head-to-reusable-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-interruption-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-finish-sampling-after-the-released-head (pins clear macs frame)
  (b* (((list prior edge ghost reference & & & cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       (head (append clear macs))
       ((list source at owner sampled) (s03-source-and-reference-state-after-clocks head prior edge ghost rom reference))
       (after-head-tx (cadddr (s03-run-active-sampler-command-history head prior edge rom reference cursor)))
       ((mv sampling suffix) (acl2::s03-split-released-slot-pins 3137 pins at rom sampled))
       (prefix (append head sampling)))
    (if (consp suffix)
        (b* (((list final-source final-at final-owner final-reference)
              (s03-source-and-reference-state-after-clocks sampling source at owner rom sampled))
             (final-tx (cadddr (s03-run-active-sampler-command-history sampling source at rom sampled after-head-tx)))
             (stop (list final-source final-at final-owner final-reference nil nil nil final-tx))
             (pin (car suffix)))
          (mv (append prefix (list pin)) (cdr suffix) (s03-sampled-interruption-cursor stop pin)))
      (mv prefix nil nil))))

(local (defthmd s03-a-binary-sampling-suffix-is-proper-and-a-released-first-pin-is-high
  (implies (acl2::tp-pins-p pins)
    (and (true-listp pins)
         (implies (consp pins)
           (or (equal (caar pins) 0) (equal (caar pins) 1)))))
  :hints (("Goal" :induct (acl2::tp-pins-p pins) :in-theory (enable acl2::tp-pins-p bitp true-listp)))))

(local (defthmd s03-a-terminal-clock-is-the-first-pin-of-the-remaining-history
  (implies (consp suffix)
    (equal (append (list (car suffix)) (cdr suffix)) suffix))
  :hints (("Goal" :in-theory (enable append)))))

(local (defthmd s03-the-completed-reply-succeeds-at-a-natural-physical-clock
  (implies (natp edge) (natp (1+ edge)))))

(local (defthmd s03-the-head-prefix-advances-to-a-natural-physical-clock
  (implies (natp start) (natp (+ start (len prefix))))))

(make-event
  (b* ((pin '(car suffix))
       (obs `(s03-observe-sampled-source-edge source ,pin edge ghost))
       (cycle `(acl2::ts-cycle ,pin edge rom reference))
       (next `(mv-nth 0 ,obs)) (owner `(mv-nth 2 ,obs)) (after `(mv-nth 0 ,cycle)))
    `(local (defthmd s03-one-matching-sample-commit-with-a-reusable-reply-is-an-exact-service-prefix
      (implies (and (consp suffix) (acl2::tp-pins-p suffix) (natp edge)
                    (s03-source-and-reference-clocks-agree-p (list ,pin) source edge ghost rom reference)
                    (s03-reusable-sampled-reply-p ,next ,owner ,after next-tx rom))
        (s03-sampled-service-prefix-p suffix (list ,pin) (cdr suffix) source edge ghost reference next-tx rom))
      :hints (("Goal"
               :use (s03-a-terminal-clock-is-the-first-pin-of-the-remaining-history
                     s03-the-completed-reply-succeeds-at-a-natural-physical-clock
                     (:instance acl2::s03-a-nonempty-binary-pin-history-begins-with-one-binary-pin (acl2::pins suffix))
                     (:instance s03-a-single-observed-clock-delivers-the-source-reference-owner-and-edge-at-its-exact-successor
                                (pin ,pin) (owner ghost))
                     (:instance s03-a-reusable-sampled-reply-is-ready-to-resume-at-a-binary-history-boundary
                                (source ,next) (owner ,owner) (reference ,after) (cursor next-tx)))
               :in-theory (union-theories '(s03-sampled-service-prefix-p natp car-cons cdr-cons
                                            (:e true-listp) (:e endp) (:e equal))
                                          (theory 'minimal-theory))
               :do-not '(preprocess)
               :do-not-induct t))))))

(make-event
  (b* ((pin '(car suffix))
       (at '(s03-source-and-reference-state-after-clocks prefix prior start owner rom sampled))
       (source `(car ,at)) (edge `(cadr ,at)) (ghost `(caddr ,at)) (reference `(cadddr ,at))
       (obs `(s03-observe-sampled-source-edge ,source ,pin ,edge ,ghost))
       (cycle `(acl2::ts-cycle ,pin ,edge rom ,reference)))
    `(local (defthmd s03-a-complete-reusable-reply-at-the-last-clock-starts-the-next-physical-pin
      (implies (and (true-listp prefix) (natp start) (acl2::tp-pins-p suffix) (consp suffix)
                    (equal (append prefix suffix) pins)
                    (s03-source-and-reference-clocks-agree-p (append prefix (list ,pin)) prior start owner rom sampled)
                    (s03-reusable-sampled-reply-p (mv-nth 0 ,obs) (mv-nth 2 ,obs) (mv-nth 0 ,cycle) next-tx rom))
        (s03-sampled-service-prefix-p pins (append prefix (list ,pin)) (cdr suffix) prior start owner sampled next-tx rom))
      :hints (("Goal"
               :use (s03-the-head-prefix-advances-to-a-natural-physical-clock
                     (:instance s03-one-matching-sample-commit-with-a-reusable-reply-is-an-exact-service-prefix
                                (source ,source) (edge ,edge) (ghost ,ghost) (reference ,reference))
                     (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                (pins prefix) (edge start) (ghost owner) (reference sampled))
                     (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                (source prior) (edge start) (ghost owner) (reference sampled) (suffix (list ,pin)))
                     (:instance s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
                                (source prior) (edge start) (reference sampled)
                                (middle suffix) (used (list ,pin)) (rest (cdr suffix)) (cursor next-tx)))
               :in-theory (union-theories '(natp (:e equal)) (theory 'minimal-theory))
               :do-not '(preprocess)
               :do-not-induct t))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (cursor '(cadddr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (tape `(acl2::tp-get :tape ,sampled))
       (head '(append clear macs)) (input `(append ,head pins))
       (after-head `(s03-source-and-reference-state-after-clocks ,head ,prior ,edge ,ghost ,rom ,sampled))
       (h-source `(car ,after-head)) (h-edge `(cadr ,after-head)) (h-ghost `(caddr ,after-head)) (h-ref `(cadddr ,after-head))
       (h-tx `(cadddr (s03-run-active-sampler-command-history ,head ,prior ,edge ,rom ,sampled ,cursor)))
       (split `(acl2::s03-split-released-slot-pins 3137 pins ,h-edge ,rom ,h-ref))
       (sampling `(mv-nth 0 ,split)) (suffix `(mv-nth 1 ,split)) (pin `(car ,suffix))
       (prefix `(append ,head ,sampling))
       (terminal `(s03-source-and-reference-state-after-clocks ,sampling ,h-source ,h-edge ,h-ghost ,rom ,h-ref))
       (terminal-tx `(cadddr (s03-run-active-sampler-command-history ,sampling ,h-source ,h-edge ,rom ,h-ref ,h-tx)))
       (stop-frame `(list (car ,terminal) (cadr ,terminal) (caddr ,terminal) (cadddr ,terminal) nil nil nil ,terminal-tx))
       (interrupt `(or (equal (car ,pin) 0) (acl2::s03-sampled-reference-receives-clear-p (cadddr ,terminal))))
       (fresh `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos)
                 (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (base `((s03-sampled-pc98-handoff-ready-p frame pos tail marks)
               (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos actual-input-ram)
               (s03-physical-normalization-matches-reference-p ,prior ,fresh ,tape)
               (subsetp-equal ,dirty acl2::*m5d-head-writes*)
               (s03-saved-exponential-response-is-safe-p ,prior) (acl2::m5dp-token-list-p ,tape)
               (true-listp ,tape) (equal pos (1- (len ,tape))) (natp ,edge)
               (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head) (acl2::tp-pins-p pins)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head ,edge ,rom ,sampled)
               (s03-source-and-reference-clocks-agree-p ,head ,prior ,edge ,ghost ,rom ,sampled))))
    `(progn
       (local (defthmd s03-the-sampled-boundary-after-the-full-released-head-is-the-first-matching-part-of-these-pins
         (implies (and ,@base)
           (and (true-listp ,prefix) (equal (append ,prefix ,suffix) ,input)
                (acl2::tp-pins-p ,suffix)
                (s03-source-and-reference-clocks-agree-p ,prefix ,prior ,edge ,ghost ,rom ,sampled)
                (implies (and (consp ,suffix) ,interrupt)
                  (s03-source-and-reference-clocks-agree-p (append ,prefix (list ,pin)) ,prior ,edge ,ghost ,rom ,sampled))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-actual-sampler-prefix-from-pc98-splits-at-the-interruption-or-last-pin
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,head) (suffix ,sampling) (source ,prior) (edge ,edge)
                                   (ghost ,ghost) (rom ,rom) (reference ,sampled))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,head) (suffix (append ,sampling (list ,pin))) (source ,prior) (edge ,edge)
                                   (ghost ,ghost) (rom ,rom) (reference ,sampled)))
                  :in-theory (union-theories '(acl2::associativity-of-append acl2::true-listp-of-append)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-from-a-complete-released-head-sampling-finishes-its-pins-or-returns-to-reusable-service
         (implies (and ,@base)
           (b* (((mv used rest next-tx) (s03-finish-sampling-after-the-released-head pins clear macs frame)))
             (s03-sampled-service-prefix-p ,input used rest ,prior ,edge ,ghost ,sampled next-tx ,rom)))
         :hints (("Goal"
                  :cases ((consp ,suffix) ,interrupt)
                  :use (s03-the-sampled-boundary-after-the-full-released-head-is-the-first-matching-part-of-these-pins
                        stories260k-fit03-the-actual-sampler-prefix-from-pc98-splits-at-the-interruption-or-last-pin
                        stories260k-fit03-the-actual-released-head-and-sampler-from-pc98-match-and-return-to-reusable-service
                        (:instance s03-the-observer-state-from-consecutive-pin-histories-is-the-composed-successor
                                   (prefix ,head) (suffix ,sampling) (prior ,prior) (edge ,edge) (ghost ,ghost)
                                   (rom ,rom) (reference ,sampled))
                        s03-a-binary-sampling-suffix-is-proper-and-a-released-first-pin-is-high
                        (:instance s03-a-binary-sampling-suffix-is-proper-and-a-released-first-pin-is-high (pins ,suffix))
                        (:instance s03-the-interrupting-reset-or-clear-returns-control-at-the-next-physical-pin
                                   (pins ,input) (prefix ,prefix) (suffix ,suffix) (frame ,stop-frame)
                                   (prior ,prior) (start ,edge) (ghost ,ghost) (sampled ,sampled))
                        (:instance s03-a-complete-reusable-reply-at-the-last-clock-starts-the-next-physical-pin
                                   (pins ,input) (prefix ,prefix) (suffix ,suffix) (prior ,prior) (start ,edge)
                                   (owner ,ghost) (sampled ,sampled) (rom ,rom)
                                   (next-tx (s03-sampled-interruption-cursor ,stop-frame ,pin))))
                  :in-theory (union-theories '(s03-finish-sampling-after-the-released-head s03-sampled-interruption-cursor
                                               s03-sampled-service-prefix-p s03-related-active-sampler-state-p
                                               s03-active-sampler-command-history-state-p acl2::associativity-of-append
                                               acl2::append-of-nil acl2::list-fix-when-true-listp acl2::tp-pins-p
                                               mv-nth car-cons cdr-cons (:e endp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
