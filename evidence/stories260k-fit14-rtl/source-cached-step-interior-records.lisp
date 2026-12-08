(in-package "SV")

(include-book "source-cached-step-commit-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-complete-writebacks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover the source observer inputs on every cached compute prefix.

(defthmd s260-cached-slot-engines-have-binary-busy-at-every-prefix
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (tx (acl2::m5d-inflight rom s))
       (after (s260-state-after-pins slot here fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-matching-running-prefix-p slot here fixed edge rom s)
                  (<= (len slot) (acl2::tp-slot (car tx))))
             (s260-engine-busy-ports-are-binary after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((equal (car (acl2::m5d-inflight (s260-trained-tensors)
                                 (s260-reference-after-pins segment origin (s260-trained-tensors) running))) :div)
                   (equal (car (acl2::m5d-inflight (s260-trained-tensors)
                                 (s260-reference-after-pins segment origin (s260-trained-tensors) running))) :isqrt))
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
                   (prefix segment))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-current-instruction-begins-in-its-control-position
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-each-permitted-segment-is-released-and-has-no-clear
                   (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-every-cached-divider-or-square-root-slot-retires-the-reference-word
                   (history (append history segment)) (prefix segment) (initial launched) (s running)
                   (fixed (s260-source-configuration)))
                 (:instance s260-unit-following-an-iterative-transaction-has-a-binary-busy
                   (age (len slot))
                   (prior (s260-state-after-pins slot (s260-state-after-pins segment launched (s260-source-configuration))
                                                (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (cold (s260-saved-engine
                           (s260-transaction-engine
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                           (s260-state-after-pins segment launched (s260-source-configuration))
                           (s260-source-configuration))))
                 (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (age 0) (engine :root))
                 (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (pins slot) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (age 0) (engine :divider)))
           :in-theory (union-theories '(s260-engine-busy-ports-are-binary s260-idle-arithmetic-units-p
                                        s260-cached-step-origin-p s260-cached-ready-slot-entry s260-ready-slot-entry
                                        s260-matching-running-prefix-p s260-iterative-slot-invariant
                                        s260-engine-operation s260-transaction-engine
                                        s260-offset-zero-at-any-slot-length s260-typed-idle-arithmetic-has-zero-busy
                                        acl2::tp-slot member-equal eq eql endp atom
                                        (:e equal) (:e bitp) (:e natp) (:e car) (:e cdr) (:e consp) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-final-slot-prefix-has-binary-engine-busy
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (true-listp segment)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (<= (len following) (s260-next-instruction-size segment origin rom running)))
             (s260-engine-busy-ports-are-binary after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-retirements-agree-through-any-uninterrupted-cached-continuation
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b following) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (fixed (s260-source-configuration)))
                 (:instance s260-cached-slot-engines-have-binary-busy-at-every-prefix (slot following)))
           :in-theory (union-theories '(s260-next-instruction-size s260-state-after-two-pin-segments)
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-continuations-have-binary-engine-busy
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following))
       (after (s260-state-after-pins whole launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (true-listp segment)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running))
             (s260-engine-busy-ports-are-binary after fixed)))
  :hints (("Goal" :induct (s260-instruction-history-induct following segment origin (s260-trained-tensors) running)
           :in-theory (union-theories '(s260-instruction-history-induct) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s260-next-cached-slot-is-ready-after-a-complete-instruction)
           :in-theory (theory 'minimal-theory))
          ("Subgoal *1/1" :use (s260-cached-final-slot-prefix-has-binary-engine-busy)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-all-cached-running-prefixes-have-binary-engine-busy
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-reference-running-input-p segment origin rom running))
             (s260-engine-busy-ports-are-binary after fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-cached-step-needs-only-reference-running-inputs (pins segment))
                 (:instance s260-first-run-empty-prefix-matches
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-cached-continuations-have-binary-engine-busy (segment nil) (following segment)))
           :expand ((append nil segment)
                    (:free (launched fixed) (s260-state-after-pins nil launched fixed))
                    (:free (origin rom running) (s260-reference-after-pins nil origin rom running)))
           :in-theory (union-theories '((:e true-listp) (:e endp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-observer-control-fields-stay-cropped-after-any-launch
  (b* ((fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (after (s260-state-after-pins segment launched fixed)))
    (and (s260-busy-age-state-is-cropped after)
         (s260-pc-key-is-cropped after)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-every-instrumented-edge-crops-the-saved-busy-and-age
                   (fixed (s260-source-configuration)) (pins launch-pin))
                 (:instance s260-every-instrumented-edge-crops-the-saved-pc
                   (fixed (s260-source-configuration)) (pins launch-pin))
                 (:instance s260-cropped-busy-and-age-are-preserved-through-any-following-pins
                   (prior (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (pins segment))
                 (:instance s260-pc-cropping-is-preserved-through-any-following-pins
                   (prior (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (pins segment)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-cached-clock-with-idle-reference-has-idle-tx
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (post (mv-nth 2 (s260-instrumented-rise ending p fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (not (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle p edge rom model)))))
             (equal (s260-pin "uart_tx" post) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-the-cached-finishing-pin-has-matched-core-contacts
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 (:instance stories260k-rtl-running-parser-and-uart-follow-the-service-through-the-completion-reply
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration)
                         origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-running-core-contacts-p (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory)))))

(defthmd s260-both-cached-engine-busy-bits-are-binary-before-the-next-compute-clock
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (whole (append segment (list (list 1 finish-rx)))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (s260-engine-busy-ports-are-binary (s260-state-after-pins segment launched fixed) fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 s260-all-cached-running-prefixes-have-binary-engine-busy)
           :in-theory (theory 'minimal-theory))))

; After issue and before retirement, the compiled work enables and the reference have no effects.

(defthm stories260k-rtl-every-interior-cached-step-clock-has-idle-tx-and-no-effects
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv record &) (s260-observe-source-edge pre post edge observer)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-quiet-running-slot-clock-p (acl2::tp-get :age model)
                                                  (car (acl2::m5d-inflight rom model))))
             (and (equal record '(((:uart-tx . 1)) nil))
                  (acl2::tp-v2-matches (list p) (list record) edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 s260-the-observer-control-fields-stay-cropped-after-any-launch
                 (:instance s260-both-cached-engine-busy-bits-are-binary-before-the-next-compute-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-clock-with-idle-reference-has-idle-tx
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-reference-cycle-has-no-effects-on-an-interior-running-clock
                   (rx finish-rx) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-covered-running-age-is-after-issue-and-before-either-final-clock
                   (age (acl2::tp-get :age (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (op (car (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                 (:instance s260-every-covered-quiet-clock-disables-observed-work
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-matched-released-no-work-clock-is-v2
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration)) (ghost observer)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-core-matches-running-model natp (:e equal) (:e <) (:e integerp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The final clock of each nonterminal instruction stores the exact reference value.

(defthmd s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (q (s260-saved-cursor before fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (s14-progress-domain q)
                  (equal (acl2::m5d-inflight rom model)
                         (s260-trained-coordinate-transaction q (acl2::tp-get :tape model)))
                  (equal (len (acl2::tp-get :tape model)) (1+ (nth 9 q))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (pins (append history segment)) (edge 1)
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                         (s260-source-configuration)))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-matching-running-prefix-p
                                        s260-core-matches-running-model s260-last-position-agrees-with-tape
                                        acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-writeback-to-a-cache-or-scratch-bank-fits-the-port
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (tx (acl2::m5d-inflight rom model))
       (bank (car (nth 2 tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (or (member-equal bank '(:kc :vc)) (acl2::m5d-scratch-type bank)))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
                 (:instance s260-reference-cache-destination-identifies-a-cache-copy-site
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-source-legal-registers-identify-live-coordinates
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration))))
                 (:instance s260-held-cache-transaction-result-fits-the-cache-word
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))
                   (tape (acl2::tp-get :tape (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-the-trained-coordinate-retirement-fits-any-scratch-destination
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))
                   (tape (acl2::tp-get :tape (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
           :in-theory (union-theories '(s260-observed-write-width s260-local-write-width
                                        member-equal eq eql (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-observed-scalar-write-width-is-the-scalar-width
  (implies (s260-scalar-key-p bank)
           (equal (s260-observed-write-width bank) (s260-scalar-width bank)))
  :hints (("Goal" :in-theory (enable s260-observed-write-width s260-local-write-width s260-scalar-key-p))))

(defthmd s260-the-reached-cached-transaction-fits-the-source-scalar-fields
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (whole (append segment (list (list 1 finish-rx)))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (acl2::m5d-original-scalar-transaction-fits (acl2::m5d-inflight rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
                 (:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment))
                 (:instance s260-source-coordinate-refines-the-original-scalar-contract
                   (pins (append history segment)) (edge 1)
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                         (s260-source-configuration)))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-core-matches-running-model
                                        s260-matching-running-prefix-p acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-writeback-to-a-scalar-bank-fits-the-port
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (tx (acl2::m5d-inflight rom model))
       (bank (car (nth 2 tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-scalar-key-p bank))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-reached-cached-transaction-fits-the-source-scalar-fields
                 (:instance s260-active-scalar-destination-is-a-singleton-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                     (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance s260-fitted-transaction-fits-the-source-scalar-fields
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                     (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                   (pair nil)))
           :in-theory (union-theories '(s260-the-observed-scalar-write-width-is-the-scalar-width)
                                      (theory 'minimal-theory)))))

(defthmd s260-every-cached-writeback-value-fits-its-port
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (tx (acl2::m5d-inflight rom model))
       (bank (car (nth 2 tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-cached-writeback-to-a-cache-or-scratch-bank-fits-the-port
                 s260-cached-writeback-to-a-scalar-bank-fits-the-port
                 (:instance s260-active-reference-write-selects-a-known-destination-bank
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-observed-destination-is-scalar-cache-or-scratch
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                     (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-nonterminal-cached-writeback-clock-satisfies-v2
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (obs (s260-observer-after-pins segment launched fixed origin launch-observer))
       (tx (acl2::m5d-inflight rom model))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv record &) (s260-observe-source-edge pre post edge obs)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (car launch-observer) (acl2::tp-get :owner running))
                  (equal (acl2::tp-get :age model) (1- (acl2::tp-slot (car tx))))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom model))))
             (acl2::tp-v2-matches (list p) (list record) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-observer-control-fields-stay-cropped-after-any-launch
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-the-last-cached-clock-has-its-exact-result
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-the-cached-commit-observer-has-the-exact-owner-and-clear-contact
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-both-cached-engine-busy-bits-are-binary-before-the-next-compute-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-clock-with-idle-reference-has-idle-tx
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-every-cached-writeback-value-fits-its-port
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-nonterminal-final-age-has-exactly-the-reference-write-effect
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-nonterminal-writeback-clock-satisfies-v2-when-its-value-fits
                   (prior (s260-state-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration)))
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (ghost (s260-observer-after-pins segment
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration) origin launch-observer))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
