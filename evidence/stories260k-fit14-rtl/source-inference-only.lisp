(in-package "SV")

(include-book "source-cached-step-running-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A reachable source state is either ready for commands or follows a verified
; launch and an uncancelled running prefix. Both modes carry the same external
; history and the same reference state.

(defun-sk s260-command-ready-with-some-uart-ghost-p (prior model)
  (exists g (s260-cached-command-ready-p prior model g)))

(defund s260-running-context-p (history prior model observer context)
  (b* (((list launch-history launch-prior launch-pin launch-observer segment) context)
       (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (origin (1+ (len launch-history)))
       ((mv launched & &) (s260-instrumented-rise launch-prior launch-pin fixed))
       (running (s260-reference-after-pins launch-history 1 rom (acl2::tp-reset))))
    (and (equal history (append launch-history segment))
         (s260-cached-step-origin-p launch-history launched running origin)
         (s260-cached-uart-entry-p launched running)
         (s260-physical-counts-match-reference launched fixed running)
         (s260-reference-counts-fit-to-run running)
         (equal (car launch-observer) (acl2::tp-get :owner running))
         (s260-reference-running-input-p segment origin rom running)
         (equal prior (s260-state-after-pins segment launched fixed))
         (equal model (s260-reference-after-pins segment origin rom running))
         (equal observer (s260-observer-after-pins segment launched fixed origin launch-observer))
         (consp (acl2::tp-get :plan model)))))

(defun-sk s260-running-with-some-launch-context-p (history prior model observer)
  (exists context (s260-running-context-p history prior model observer context)))

(defund s260-service-proof-invariant-p (history prior model observer)
  (and (acl2::tp-pins-p history)
       (equal model (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
       (or (s260-command-ready-with-some-uart-ghost-p prior model)
           (s260-running-with-some-launch-context-p history prior model observer))))

(defthmd s260-command-ready-implies-reference-has-no-running-plan
  (implies (s260-cached-command-ready-p prior model g)
           (not (acl2::tp-get :plan model)))
  :hints (("Goal" :in-theory (union-theories '(s260-cached-command-ready-p
                         s260-command-state-with-cache-p s260-command-invariant)
                                      (theory 'minimal-theory)))))

(defthmd s260-start-command-is-zero-or-one
  (bitp (nth 1 (s260-nonrunning-actions model)))
  :hints (("Goal" :in-theory (union-theories '(s260-nonrunning-actions s260-reference-actions
                        s260-run-nth-cons (:e bitp) (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Establish the source record and next mode for each kind of sampled edge.

(defthmd s260-released-command-without-start-matches-v2-and-restores-command-state
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model)))
    (implies (and (natp edge) (bitp rx) (s260-cached-command-ready-p prior model g)
                  (not (equal (nth 1 (s260-nonrunning-actions model)) 1)))
             (and (s260-command-ready-with-some-uart-ghost-p next ref)
                  (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-start-command-is-zero-or-one)
                 (:instance stories260k-rtl-binary-command-clocks-preserve-all-next-step-premises
                   (p (list 1 rx)) (rom (s260-trained-tensors)) (s model) (owner observer) (rest nil) (records nil))
                 (:instance s260-an-observed-singleton-is-its-sampled-edge
                   (p (list 1 rx)) (fixed (s260-source-configuration)) (ghost observer))
                 (:instance s260-command-ready-with-some-uart-ghost-p-suff
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge (s260-trained-tensors) model)))
                   (g (s260-ghost-after-command-pin (list 1 rx) prior (s260-source-configuration) g))))
           :expand ((:free (e rom state) (acl2::tp-v2-matches nil nil e rom state)))
           :in-theory (union-theories '(bitp eql (:e bitp) (:e eql) (:e equal) (:e len)
                                        (:e true-listp) true-listp len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-reset-cycle-sets-the-reset-state
  (equal (mv-nth 0 (acl2::tp-cycle (list 0 rx) edge rom model))
         (acl2::tp-reset))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-cycle eql mv-nth (:e equal) (:e eql)
                                        (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-sampled-reset-matches-v2-and-restores-command-state
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 0 rx))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model)))
    (implies (and (natp edge) (bitp rx))
             (and (s260-command-ready-with-some-uart-ghost-p next ref)
                  (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-a-reset-pin-establishes-all-next-step-premises
                 (:instance s260-observe-suffix-across-reset
                   (tail nil) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s model) (ghost observer))
                 (:instance s260-command-ready-with-some-uart-ghost-p-suff
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) (s260-source-configuration))))
                   (model (acl2::tp-reset)) (g nil)))
           :expand ((:free (e rom state) (acl2::tp-v2-matches nil nil e rom state))
                    (:free (st fixed e observer) (s260-observed-trace nil st fixed e observer)))
           :in-theory (union-theories '(s260-reference-reset-cycle-sets-the-reset-state endp atom (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-empty-segment-is-a-reference-running-input
  (s260-reference-running-input-p nil edge rom s)
  :hints (("Goal" :expand ((s260-model-without-cancel nil edge rom s)
                           (s260-reference-run-active-before-each-pin-p nil edge rom s))
           :in-theory (union-theories '(s260-reference-running-input-p (:e acl2::tp-pins-p)
                                        (:e s260-released-inputs-p) (:e consp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-command-start-matches-v2-and-opens-a-running-context
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history))) (through (append history (list (list 1 rx))))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (acl2::tp-pins-p history) (bitp rx)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-cached-command-ready-p prior model g)
                  (equal (nth 1 (s260-nonrunning-actions model)) 1))
             (and (s260-running-with-some-launch-context-p through next ref obs)
                  (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-an-accepted-command-starts-the-next-cached-step-with-all-its-premises
                   (rest nil) (records nil))
                 (:instance s260-reference-launches-the-plan-from-the-cached-count
                   (s model) (edge (1+ (len history))) (rom (s260-trained-tensors)))
                 (:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                   (history (append history (list (list 1 rx)))) (launched (mv-nth 0 (s260-instrumented-rise prior
                       (list 1 rx) (s260-source-configuration)))) (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+
                       (len history)) (s260-trained-tensors) model))) (origin (1+ (1+ (len history)))))
                 (:instance s260-aligned-engine-has-a-plan (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx)
                     (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle
                     (list 1 rx) (1+ (len history)) (s260-trained-tensors) model))) (rom (s260-trained-tensors)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix history) (p (list 1 rx)) (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset)))
                 (:instance s260-running-with-some-launch-context-p-suff
                   (history (append history (list (list 1 rx)))) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx)
                       (s260-source-configuration)))) (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history))
                       (s260-trained-tensors) model))) (observer (mv-nth 1 (s260-observe-source-edge (mv-nth 1
                       (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (mv-nth 2
                       (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (1+ (len history)) observer)))
                   (context (list (append history (list (list 1 rx))) prior (list 1 rx) (mv-nth 1 (s260-observe-source-edge
                       (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (mv-nth 2
                       (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (1+
                       (len history)) observer)) nil)))
                 (:instance s260-an-observed-singleton-is-its-sampled-edge
                   (p (list 1 rx)) (edge (1+ (len history))) (fixed (s260-source-configuration)) (ghost observer)))
           :expand ((:free (e rom st) (acl2::tp-v2-matches nil nil e rom st))
                    (:free (st f) (s260-state-after-pins nil st f))
                    (:free (st e rom) (s260-reference-after-pins nil e rom st))
                    (:free (st f e g) (s260-observer-after-pins nil st f e g)))
           :in-theory (union-theories '(s260-running-context-p s260-empty-segment-is-a-reference-running-input
                         s260-command-ready-implies-reference-has-no-running-plan
                         acl2::len-of-append acl2::associativity-of-+ acl2::commutativity-of-+
                         acl2::append-when-not-consp acl2::append-of-nil
                         acl2::list-fix-when-true-listp acl2::true-listp-of-append
                         s260-exp-correct-pin-list-has-a-correct-shorter-prefix
                         (:e true-listp) (:e natp) len (:type-prescription len) acl2::fold-consts-in-+
                         (:e equal) (:e len) (:e consp) (:e eql) (:e binary-+) (:e nfix)
                         eql endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-binary-clear-in-a-running-step-matches-v2-and-reopens-command-state
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-running-context-p history prior model observer
                                          (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (s260-reference-cancel-p model))
             (and (s260-command-ready-with-some-uart-ghost-p next ref)
                  (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                       edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-run-segment-starts-in-the-original-history
                   (launched (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin (s260-source-configuration)))) (origin
                       (1+ (len launch-history))) (running (s260-reference-after-pins launch-history 1 (s260-trained-tensors)
                       (acl2::tp-reset))))
                 (:instance stories260k-rtl-a-clear-interrupting-any-cached-step-restores-all-next-step-premises
                   (history launch-history) (launched (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin
                       (s260-source-configuration)))) (origin (1+ (len launch-history))) (running
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset))) (next-rx rx))
                 (:instance s260-command-ready-with-some-uart-ghost-p-suff
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))) (model (mv-nth 0
                       (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) model)))
                   (g (s260-next-command-ghost prior rx (s260-source-configuration) (s260-compute-ghost-after-pins segment
                       (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) (1+ (len launch-history)) (s260-trained-tensors)
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset)) nil))))
                 (:instance s260-an-observed-singleton-is-its-sampled-edge
                   (p (list 1 rx)) (fixed (s260-source-configuration)) (edge (1+ (len history))) (ghost observer))
                 (:instance s260-one-reference-record-with-its-own-effects-and-fresh-token-matches-v2
                   (p (list 1 rx)) (edge (1+ (len history))) (rom (s260-trained-tensors)) (s model) (record (mv-nth 0
                       (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (list 1 rx)
                       (s260-source-configuration))) (mv-nth 2 (s260-instrumented-rise prior (list 1 rx)
                       (s260-source-configuration))) (1+ (len history)) observer)))))
           :in-theory (union-theories '(s260-running-context-p true-listp
                                        (:e true-listp) (:e consp) (:e equal) (:e bitp)
                                        endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reference-running-segment-is-a-proper-list
  (implies (s260-reference-running-input-p segment origin rom running)
           (true-listp segment))
  :hints (("Goal" :use ((:instance s260-reference-pin-lists-are-proper (pins segment)))
           :in-theory (union-theories '(s260-reference-running-input-p) (theory 'minimal-theory)))))

(defthmd s260-a-released-running-context-extends-the-reference-segment
  (b* ((rom (s260-trained-tensors)) (origin (1+ (len launch-history)))
       (running (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset))))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model)))
             (and (true-listp segment)
                  (equal (+ origin (len segment)) (1+ (len history)))
                  (s260-reference-running-input-p (append segment (list (list 1 rx))) origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-run-segment-starts-in-the-original-history
                   (launched (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin (s260-source-configuration)))) (origin
                       (1+ (len launch-history))) (running (s260-reference-after-pins launch-history 1 (s260-trained-tensors)
                       (acl2::tp-reset))))
                 (:instance s260-a-reference-running-segment-is-a-proper-list
                   (origin (1+ (len launch-history))) (rom (s260-trained-tensors)) (running
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset))))
                 (:instance s260-a-live-reference-run-extends-on-a-released-pin-without-clear
                   (prefix segment) (edge (1+ (len launch-history))) (rom (s260-trained-tensors)) (s
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset)))))
           :in-theory (union-theories '(s260-running-context-p natp (:type-prescription len)
                                      (:e equal) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-context-matches-v2-on-a-released-noncancelling-edge
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 rx)) (edge (1+ (len history))))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model)))
             (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                  edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-released-running-context-extends-the-reference-segment
                 (:instance stories260k-rtl-each-uncancelled-cached-running-clock-satisfies-v2
                   (history launch-history) (prior launch-prior)
                   (origin (1+ (len launch-history))) (running (s260-reference-after-pins launch-history 1
                       (s260-trained-tensors) (acl2::tp-reset))) (finish-rx rx)))
           :in-theory (union-theories '(s260-running-context-p car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-context-commit-restores-command-mode
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model))
                  commit)
             (s260-command-ready-with-some-uart-ghost-p next ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-released-running-context-extends-the-reference-segment
                 (:instance stories260k-rtl-every-cached-commit-restores-all-next-step-premises
                   (history launch-history) (launched (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin
                       (s260-source-configuration)))) (origin (1+ (len launch-history))) (running
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset))) (finish-rx rx))
                 (:instance s260-command-ready-with-some-uart-ghost-p-suff
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))) (model (mv-nth 0
                       (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) model)))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 rx))) (mv-nth 0
                       (s260-instrumented-rise launch-prior launch-pin (s260-source-configuration)))
                       (s260-source-configuration) (1+ (len launch-history)) (s260-trained-tensors)
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset)) nil))))
           :in-theory (union-theories '(s260-running-context-p car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-context-stays-active-after-a-released-noncommitting-edge
  (b* ((rom (s260-trained-tensors)) (p (list 1 rx)) (edge (1+ (len history)))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model)))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model))
                  (not commit))
             (consp (acl2::tp-get :plan ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-released-running-context-extends-the-reference-segment
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (history launch-history) (launched (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin
                       (s260-source-configuration)))) (origin (1+ (len launch-history))) (running
                       (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset))) (finish-rx rx))
                 (:instance s260-first-run-done-at-pair
                   (p (list 1 rx)) (fixed (s260-source-configuration)) (edge (1+ (len history))) (rom (s260-trained-tensors))
                       (s model))
                 (:instance s260-aligned-engine-has-a-plan (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx)
                     (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle
                     (list 1 rx) (1+ (len history)) (s260-trained-tensors) model))) (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-running-context-p s260-same-service-state
                         true-listp len (:e true-listp) (:e len) (:e equal) (:e bitp) (:e binary-+)
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-released-noncommitting-edge-extends-the-running-context
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model))
                  (not commit))
             (s260-running-with-some-launch-context-p (append history (list p)) next ref obs)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-released-running-context-extends-the-reference-segment
                 s260-a-running-context-stays-active-after-a-released-noncommitting-edge
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix segment) (prior (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin
                       (s260-source-configuration)))) (fixed (s260-source-configuration)) (p (list 1 rx)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix segment) (s (s260-reference-after-pins launch-history 1 (s260-trained-tensors) (acl2::tp-reset)))
                       (edge (1+ (len launch-history))) (rom (s260-trained-tensors)) (p (list 1 rx)))
                 (:instance s260-observer-after-the-appended-pin-is-the-next-ghost
                   (a segment) (prior (mv-nth 0 (s260-instrumented-rise launch-prior launch-pin
                       (s260-source-configuration)))) (edge (1+ (len launch-history))) (fixed (s260-source-configuration))
                       (ghost launch-observer) (p (list 1 rx)))
                 (:instance s260-running-with-some-launch-context-p-suff
                   (history (append history (list (list 1 rx)))) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx)
                       (s260-source-configuration)))) (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history))
                       (s260-trained-tensors) model))) (observer (mv-nth 1 (s260-observe-source-edge (mv-nth 1
                       (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (mv-nth 2
                       (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))) (1+ (len history)) observer)))
                   (context (list launch-history launch-prior launch-pin launch-observer (append segment (list
                       (list 1 rx)))))))
           :in-theory (union-theories '(s260-running-context-p acl2::associativity-of-append
                         natp (:type-prescription len) (:e equal) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-uncancelled-running-edge-matches-v2-and-advances-the-current-mode
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & commit) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (s260-running-context-p history prior model observer
        (list launch-history launch-prior launch-pin launch-observer segment))
                  (bitp rx) (not (s260-reference-cancel-p model)))
             (and (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model)
                  (if commit
                      (s260-command-ready-with-some-uart-ghost-p next ref)
                    (s260-running-with-some-launch-context-p (append history (list p)) next ref obs)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-running-context-matches-v2-on-a-released-noncancelling-edge
                 s260-a-running-context-commit-restores-command-mode
                 s260-a-released-noncommitting-edge-extends-the-running-context)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-command-witness-supplies-its-uart-ghost
  (implies (s260-command-ready-with-some-uart-ghost-p prior model)
           (s260-cached-command-ready-p prior model
              (s260-command-ready-with-some-uart-ghost-p-witness prior model)))
  :hints (("Goal" :in-theory (union-theories '(s260-command-ready-with-some-uart-ghost-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-running-witness-supplies-its-actual-launch-context
  (implies (s260-running-with-some-launch-context-p history prior model observer)
           (s260-running-context-p history prior model observer
               (s260-running-with-some-launch-context-p-witness history prior model observer)))
  :hints (("Goal" :in-theory (union-theories '(s260-running-with-some-launch-context-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-running-context-depends-on-its-five-fields
  (equal (s260-running-context-p history prior model observer context)
         (s260-running-context-p history prior model observer
           (list (car context) (cadr context) (caddr context) (cadddr context) (car (cddddr context)))))
  :hints (("Goal" :in-theory (union-theories '(s260-running-context-p car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-released-clock-in-command-mode-matches-and-stays-in-a-valid-mode
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (acl2::tp-pins-p history) (bitp rx)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-command-ready-with-some-uart-ghost-p prior model))
             (and (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model)
                  (or (s260-command-ready-with-some-uart-ghost-p next ref)
                      (s260-running-with-some-launch-context-p (append history (list p)) next ref obs)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-command-witness-supplies-its-uart-ghost
                 (:instance s260-released-command-without-start-matches-v2-and-restores-command-state
                   (edge (1+ (len history))) (g (s260-command-ready-with-some-uart-ghost-p-witness prior model)))
                 (:instance s260-command-start-matches-v2-and-opens-a-running-context
                   (g (s260-command-ready-with-some-uart-ghost-p-witness prior model))))
           :in-theory (union-theories '(natp (:type-prescription len) (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-released-clock-in-running-mode-matches-and-stays-in-a-valid-mode
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 rx)) (edge (1+ (len history)))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (bitp rx) (s260-running-with-some-launch-context-p history prior model observer))
             (and (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                      edge rom model)
                  (or (s260-command-ready-with-some-uart-ghost-p next ref)
                      (s260-running-with-some-launch-context-p (append history (list p)) next ref obs)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-running-witness-supplies-its-actual-launch-context
                 (:instance s260-running-context-depends-on-its-five-fields (context
                     (s260-running-with-some-launch-context-p-witness history prior model observer)))
                 (:instance s260-binary-clear-in-a-running-step-matches-v2-and-reopens-command-state
                   (launch-history (car (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-prior (cadr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-pin (caddr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-observer (cadddr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (segment (car (cddddr (s260-running-with-some-launch-context-p-witness history prior model observer)))))
                 (:instance s260-an-uncancelled-running-edge-matches-v2-and-advances-the-current-mode
                   (launch-history (car (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-prior (cadr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-pin (caddr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (launch-observer (cadddr (s260-running-with-some-launch-context-p-witness history prior model observer)))
                   (segment (car (cddddr (s260-running-with-some-launch-context-p-witness history prior model observer))))))
           :in-theory (theory 'minimal-theory))))

; Induct on finite pin histories from the compulsory reset. Then lift the
; result through the board boundary's measured reset and UART contacts.

(defthmd s260-a-binary-service-edge-preserves-the-proof-invariant-and-matches-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (edge (1+ (len history)))
       ((mv next pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom model))
       ((mv & obs) (s260-observe-source-edge pre post edge observer)))
    (implies (and (s260-service-proof-invariant-p history prior model observer)
                  (acl2::tp-pins-p (list p)))
             (and (s260-service-proof-invariant-p (append history (list p)) next ref obs)
                  (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) prior fixed edge observer)
                                       edge rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-sampled-reset-matches-v2-and-restores-command-state
                   (rx (cadr p)) (edge (1+ (len history))))
                 (:instance s260-a-released-clock-in-command-mode-matches-and-stays-in-a-valid-mode (rx (cadr p)))
                 (:instance s260-a-released-clock-in-running-mode-matches-and-stays-in-a-valid-mode (rx (cadr p)))
                 (:instance s260-binary-pin-histories-append (a history) (b (list p)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix history) (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset))))
           :expand ((acl2::tp-pins-p (list p)))
           :in-theory (union-theories '(s260-service-proof-invariant-p
                         (:e natp) natp (:type-prescription len) (:e equal)
                         (:e consp) (:e bitp) atom endp car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-compulsory-reset-establishes-the-reachable-service-invariant
  (s260-service-proof-invariant-p nil (s260-post-reset-state powerup) (acl2::tp-reset) nil)
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-a-reset-pin-establishes-all-next-step-premises
                   (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1))
                 (:instance s260-command-ready-with-some-uart-ghost-p-suff
                   (prior (s260-post-reset-state powerup)) (model (acl2::tp-reset)) (g nil)))
           :expand ((:free (e rom st) (s260-reference-after-pins nil e rom st)))
           :in-theory (union-theories '(s260-service-proof-invariant-p s260-post-reset-state
                         (:e acl2::tp-pins-p) (:e bitp) (:e equal) (:e consp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-binary-pin-history-extends-the-service-invariant-and-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (initial (s260-post-reset-state powerup))
       (prior (s260-state-after-pins history initial fixed))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (observer (s260-observer-after-pins history initial fixed 1 nil))
       (full (append history (list p)))
       (next (s260-state-after-pins full initial fixed))
       (ref (s260-reference-after-pins full 1 rom (acl2::tp-reset)))
       (obs (s260-observer-after-pins full initial fixed 1 nil)))
    (implies (and (s260-service-proof-invariant-p history prior model observer)
                  (acl2::tp-v2-matches history (s260-observed-trace history initial fixed 1 nil)
                                       1 rom (acl2::tp-reset))
                  (acl2::tp-pins-p (list p)))
             (and (s260-service-proof-invariant-p full next ref obs)
                  (acl2::tp-v2-matches full (s260-observed-trace full initial fixed 1 nil)
                                       1 rom (acl2::tp-reset)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-binary-service-edge-preserves-the-proof-invariant-and-matches-v2
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))) (model
                       (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))) (observer
                       (s260-observer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) 1 nil)))
                 (:instance s260-exp-state-after-the-appended-pin
                   (prefix history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)))
                 (:instance s260-exp-reference-after-the-appended-pin
                   (prefix history) (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset)))
                 (:instance s260-observer-after-the-appended-pin-is-the-next-ghost
                   (a history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1)
                       (ghost nil))
                 (:instance stories260k-rtl-v2-traces-compose-at-every-edge-with-the-measured-state-and-owner
                   (a history) (b (list p))
                   (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (rom
                       (s260-trained-tensors))
                   (s (acl2::tp-reset)) (ghost nil)))
           :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-a-nonempty-binary-history-is-its-prefix-and-binary-final-pin
  (b* ((prefix (s260-exp-prefix-before-final-pin history)) (p (car (last history))))
    (implies (and (consp history) (acl2::tp-pins-p history))
             (and (equal (append prefix (list p)) history)
                  (acl2::tp-pins-p prefix)
                  (acl2::tp-pins-p (list p)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin (pins history))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix (pins history))
                 (:instance s260-reference-pin-lists-are-proper
                   (pins (s260-exp-prefix-before-final-pin history)))
                 (:instance s260-binary-pins-in-each-part
                   (a (s260-exp-prefix-before-final-pin history)) (b (list (car (last history))))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-from-reset-the-service-and-observed-trace-match-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (initial (s260-post-reset-state powerup))
       (prior (s260-state-after-pins history initial fixed))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (observer (s260-observer-after-pins history initial fixed 1 nil)))
    (implies (acl2::tp-pins-p history)
             (and (s260-service-proof-invariant-p history prior model observer)
                  (acl2::tp-v2-matches history (s260-observed-trace history initial fixed 1 nil)
                                       1 rom (acl2::tp-reset)))))
  :hints (("Goal" :induct (s260-exp-induct-by-dropping-the-final-pin history)
           :in-theory (union-theories '(s260-exp-induct-by-dropping-the-final-pin atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use (s260-the-compulsory-reset-establishes-the-reachable-service-invariant)
           :expand ((acl2::tp-pins-p history)
                    (:free (st f) (s260-state-after-pins nil st f))
                    (:free (e rom st) (s260-reference-after-pins nil e rom st))
                    (:free (st f e obs) (s260-observer-after-pins nil st f e obs))
                    (:free (st f e obs) (s260-observed-trace nil st f e obs))
                    (:free (e rom st) (acl2::tp-v2-matches nil nil e rom st)))
           :in-theory (union-theories '(atom endp (:e consp) (:e equal)) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use (s260-a-nonempty-binary-history-is-its-prefix-and-binary-final-pin
                 (:instance s260-a-binary-pin-history-extends-the-service-invariant-and-v2
                   (history (s260-exp-prefix-before-final-pin history)) (p (car (last history)))))
           :in-theory (union-theories '(atom endp) (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-the-observed-suffix-follows-the-compulsory-reset
  (equal (cdr (s260-observed-from-reset history powerup))
         (s260-observed-trace history (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))
  :hints (("Goal"
           :use ((:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
                   (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))
                   (fixed (s260-source-configuration)) (edge 0) (rx 1) (ghost nil)))
           :expand ((:free (st fixed) (s260-observed-trace (cons '(0 1) history) st fixed 0 nil)))
           :in-theory (union-theories '(s260-observed-from-reset s260-post-reset-state nfix
                         (:e nfix) (:e binary-+) (:e equal) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-inference-only
  (implies (acl2::tp-pins-p history)
           (let ((observed (s260-observed-from-reset history powerup)))
             (and (consp observed)
                  (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
                  (acl2::tp-v2-matches history (cdr observed) 1 (s260-trained-tensors) (acl2::tp-reset)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-from-reset-the-service-and-observed-trace-match-v2
                 s260-the-observed-suffix-follows-the-compulsory-reset
                 s260-compulsory-trace-is-nonempty
                 stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-rtl-post-reset-physical-tx-and-ordered-effects-follow-the-reference
  (b* ((rom (s260-trained-tensors)) (initial (acl2::tp-reset))
       (observed (s260-observed-from-reset history powerup)))
    (implies (acl2::tp-pins-p history)
             (and (equal (cdr (s260-driven-tx-pins (s260-tx-line
                                                    (s260-configured-run-from-reset history powerup))))
                         (s260-reference-tx-pins history 1 rom initial))
                  (s260-reference-effects-match history (cdr observed) 1 rom initial))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-inference-only
                 (:instance stories260k-rtl-post-reset-v2-reduces-to-physical-tx-and-ordered-effects
                   (rom (s260-trained-tensors))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-rtl-board-inference-only-from-the-first-reset-edge
  (b* ((boundary (s260-rtl-boundary-from-initial-phase fall-first before-button before-lock))
       (pins (s260-rtl-service-pins rows boundary))
       (observed (s260-observed-board-trace rows fall-first before-button before-lock powerup)))
    (implies (and (s260-rtl-raw-history-p rows) (bitp before-button) (bitp before-lock))
             (and (acl2::tp-v2-matches pins observed 0 (s260-trained-tensors) state0)
                  (implies (consp rows)
                           (equal (car observed) '(((:uart-tx . 1)) ((:reset))))))))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp rows))
           :use (stories260k-rtl-startup-pins-follow-two-sample-reset
                 stories260k-rtl-board-observer-starts-on-the-first-real-rise
                 (:instance stories260k-rtl-board-v2-on-any-history-reduces-to-its-post-reset-suffix
                   (rom (s260-trained-tensors)))
                 s260-raw-history-has-binary-suffix
                 (:instance stories260k-rtl-inference-only
                   (history (cdr (s260-expected-service-pins rows 0 0)))))
           :expand ((s260-expected-service-pins rows 0 0))
           :in-theory (union-theories '(s260-v2-empty atom endp (:e equal) (:e consp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
