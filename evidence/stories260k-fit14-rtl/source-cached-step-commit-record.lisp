(in-package "SV")

(include-book "source-cached-command-boundaries" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover the scalar width, the owner, and the exact retiring result on the terminal clock.

(defthmd s260-the-final-cached-scalar-has-its-exact-source-width
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (mv-nth 2 (acl2::tp-cycle p edge rom model)))
             (signed-byte-p 48 (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance s260-first-commit-is-the-last-clock-of-the-final-maximum
                   (rx finish-rx) (edge (+ origin (len segment))) (rom (s260-trained-tensors))
                   (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-source-coordinate-refines-the-original-scalar-contract
                   (pins (append history segment)) (edge 1)
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                         (s260-source-configuration))))
                 (:instance s260-fitted-transaction-fits-the-source-scalar-fields
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                   (bank :best) (pair nil)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-matching-running-prefix-p
                                        s260-core-matches-running-model s260-last-position-agrees-with-tape
                                        (:e s260-scalar-key-p) (:e s260-scalar-width))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-commit-observer-has-the-exact-owner-and-clear-contact
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (obs (s260-observer-after-pins segment launched fixed origin launch-observer)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (car launch-observer) (acl2::tp-get :owner running)))
             (and (equal (car obs) (acl2::tp-get :owner model))
                  (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise before p fixed))) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cached-step-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 (:instance s260-cached-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-the-commit-edge-has-matching-context-after-an-uninterrupted-prefix
                   (prior launched) (edge origin) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s running) (ghost launch-observer)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-the-last-cached-clock-has-its-exact-result
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (pre (mv-nth 1 (s260-service-rise before p fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (s260-completed-result-agrees pre (acl2::m5d-inflight rom model) (acl2::tp-get :age model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-a-matching-compute-history-splits-into-matching-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (s running))
                 (:instance s260-a-binary-matching-single-clock-has-the-correct-result
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory))))

; The final scalar store, winner read, and tape write form one V2 record in source order.

(defthmd s260-a-cached-commit-observes-all-ordered-effects-and-drops-the-owner
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (obs (s260-observer-after-pins segment launched fixed origin launch-observer))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       ((mv & effects commit) (acl2::tp-cycle p edge rom model))
       ((mv record next-obs) (s260-observe-source-edge pre post edge obs)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (equal (car launch-observer) (acl2::tp-get :owner running))
                  commit)
             (and (equal (cadr record) effects) (not next-obs))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-cached-finishing-pin-has-matched-core-contacts
                 s260-the-final-cached-scalar-has-its-exact-source-width
                 s260-the-cached-commit-observer-has-the-exact-owner-and-clear-contact
                 s260-the-last-cached-clock-has-its-exact-result
                 s260-the-cached-commit-establishes-the-reference-command-shape
                 (:instance s260-a-cached-step-ending-in-a-reply-has-parked-units
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-a-cached-commit-writes-the-token-and-preserves-known-tape-words
                   (probe 0))
                 s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 (:instance s260-full-effects-agree-on-the-completion-edge
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (ghost (s260-observer-after-pins segment launched (s260-source-configuration)
                          origin launch-observer)) (edge (+ origin (len segment)))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin
                                        (:e unsigned-byte-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cached-finishing-record-has-the-reference-tx-bit
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       ((mv final & &) (acl2::tp-cycle p edge rom model))
       ((mv record &) (s260-observe-source-edge pre post edge obs)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running))
             (and (true-listp record) (equal (len record) 2)
                  (equal (car record)
                         (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx final))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-the-cached-finishing-pin-has-matched-core-contacts
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a segment) (b (list (list 1 finish-rx))) (edge origin)
                   (rom (s260-trained-tensors)) (s running))
                 stories260k-rtl-cached-step-retirements-uart-and-clear-follow-the-reference-from-external-inputs
                 (:instance s260-running-record-on-one-edge
                   (p (list 1 finish-rx)) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (owner obs)
                   (g (s260-compute-ghost-after-pins segment launched (s260-source-configuration)
                        origin (s260-trained-tensors) running nil))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-observed-record-reports-physical-tx
                   (pre (mv-nth 1 (s260-instrumented-rise
                                    (s260-state-after-pins segment launched (s260-source-configuration))
                                    (list 1 finish-rx) (s260-source-configuration))))
                   (post (mv-nth 2 (s260-instrumented-rise
                                     (s260-state-after-pins segment launched (s260-source-configuration))
                                     (list 1 finish-rx) (s260-source-configuration))))
                   (edge (+ origin (len segment))) (ghost obs)))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-cached-commit-clock-satisfies-v2-and-commits-a-fresh-greedy-token
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (edge (+ origin (len segment)))
       (obs (s260-observer-after-pins segment launched fixed origin launch-observer))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       ((mv final effects commit) (acl2::tp-cycle p edge rom model))
       ((mv record next-obs) (s260-observe-source-edge pre post edge obs)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (equal (car launch-observer) (acl2::tp-get :owner running))
                  commit)
             (and (equal record (list (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx final)))) effects))
                  (not next-obs)
                  (acl2::tp-v2-matches (list p) (list record) edge rom model)
                  (equal (s260-pin "winner" pre) (acl2::tp-greedy rom (car commit))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-commit-observes-all-ordered-effects-and-drops-the-owner
                 (:instance s260-the-cached-finishing-record-has-the-reference-tx-bit
                   (obs (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-observer)))
                 stories260k-rtl-a-cached-step-commit-drives-the-fresh-greedy-token
                 s260-the-cached-finishing-pin-has-matched-core-contacts
                 (:instance s260-reference-cycle-effects-are-a-true-list
                   (p (list 1 finish-rx)) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-one-reference-record-with-its-own-effects-and-fresh-token-matches-v2
                   (p (list 1 finish-rx)) (rom (s260-trained-tensors)) (edge (+ origin (len segment)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (record (mv-nth 0 (s260-observe-source-edge
                     (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (+ origin (len segment))
                     (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-observer)))))
                 (:instance s260-a-two-field-record-is-determined-by-its-fields
                   (record (mv-nth 0 (s260-observe-source-edge
                     (mv-nth 1 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (mv-nth 2 (s260-instrumented-rise (s260-state-after-pins segment launched (s260-source-configuration))
                                (list 1 finish-rx) (s260-source-configuration)))
                     (+ origin (len segment))
                     (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-observer))))))
           :in-theory (union-theories '(s260-running-core-contacts-p
                                        cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
