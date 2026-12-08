(in-package "SV")

(include-book "source-cached-step-issue-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-reset-recovery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))


; Cover every compute phase on the released, uncancelled portion of a STEP.

(defthmd s260-an-observed-singleton-is-its-sampled-edge
  (b* (((mv & pre post) (s260-instrumented-rise prior p fixed))
       ((mv record &) (s260-observe-source-edge pre post edge ghost)))
    (equal (s260-observed-trace (list p) prior fixed edge ghost)
           (list record)))
  :hints (("Goal" :expand ((s260-observed-trace (list p) prior fixed edge ghost)
                           (:free (state i obs) (s260-observed-trace nil state fixed i obs)))
           :in-theory (union-theories '(endp atom car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-each-uncancelled-cached-running-clock-satisfies-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (before (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx))
       (edge (+ origin (len segment)))
       (obs (s260-observer-after-pins segment launched fixed origin launch-observer)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (equal (car launch-observer) (acl2::tp-get :owner running))
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (acl2::tp-v2-matches (list p) (s260-observed-trace (list p) before fixed edge obs) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-every-aligned-compute-clock-is-fetch-issue-interior-or-retirement
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-cached-commit-observer-has-the-exact-owner-and-clear-contact (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance stories260k-rtl-every-cached-first-fetch-clock-satisfies-v2 (ghost (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration) origin launch-observer)))
                 (:instance stories260k-rtl-every-cached-second-fetch-clock-satisfies-v2 (ghost (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration) origin launch-observer)))
                 (:instance stories260k-rtl-every-cached-issue-clock-satisfies-v2 (launch-ghost launch-observer))
                 (:instance stories260k-rtl-every-interior-cached-step-clock-has-idle-tx-and-no-effects (observer (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration) origin launch-observer)))
                 stories260k-rtl-every-nonterminal-cached-writeback-clock-satisfies-v2
                 (:instance stories260k-rtl-every-cached-commit-clock-satisfies-v2-and-commits-a-fresh-greedy-token
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-an-observed-singleton-is-its-sampled-edge
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (p (list 1 finish-rx))
                   (edge (+ origin (len segment))) (ghost (s260-observer-after-pins segment (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration))) (s260-source-configuration) origin launch-observer))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

; Join those clocks with their physical and reference states and observer history.

(defthmd s260-a-nonempty-running-segment-ends-in-a-released-binary-pin
  (b* ((prefix (s260-exp-prefix-before-final-pin segment))
       (p (car (last segment))))
    (implies (and (natp origin) (consp segment)
                  (s260-reference-running-input-p segment origin rom running))
             (and (true-listp prefix)
                  (bitp (cadr p)) (equal p (list 1 (cadr p)))
                  (equal (append prefix (list p)) segment)
                  (s260-reference-running-input-p prefix origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin (pins segment))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix (pins segment))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix
                   (pins (s260-exp-prefix-before-final-pin segment)))
                 (:instance s260-reference-running-input-splits-into-prefix-and-suffix
                   (a (s260-exp-prefix-before-final-pin segment)) (b (list (car (last segment))))
                   (edge origin) (s running))
                 (:instance s260-binary-pin-is-a-pair (p (car (last segment)))))
           :expand ((:free (i s) (s260-reference-running-input-p (list (car (last segment))) i rom s))
                    (s260-released-inputs-p (list (car (last segment))))
                    (acl2::tp-pins-p (list (car (last segment)))))
           :in-theory (union-theories '(s260-reference-running-input-p atom endp car-cons cdr-cons
                                        (:e bitp) (:e consp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-uncancelled-cached-step-segment-satisfies-v2
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (s260-physical-counts-match-reference launched fixed running)
                  (s260-reference-counts-fit-to-run running)
                  (equal (car launch-observer) (acl2::tp-get :owner running))
                  (s260-reference-running-input-p segment origin rom running))
             (acl2::tp-v2-matches segment
               (s260-observed-trace segment launched fixed origin launch-observer)
               origin rom running)))
  :hints (("Goal" :induct (s260-exp-induct-by-dropping-the-final-pin segment)
           :in-theory (union-theories '(s260-exp-induct-by-dropping-the-final-pin atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :expand ((:free (prior fixed edge ghost) (s260-observed-trace segment prior fixed edge ghost))
                    (:free (records edge rom s) (acl2::tp-v2-matches segment records edge rom s)))
           :in-theory (union-theories '(atom endp) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-nonempty-running-segment-ends-in-a-released-binary-pin
                   (rom (s260-trained-tensors)))
                 (:instance stories260k-rtl-each-uncancelled-cached-running-clock-satisfies-v2
                   (segment (s260-exp-prefix-before-final-pin segment)) (finish-rx (cadr (car (last segment)))))
                 (:instance stories260k-rtl-v2-traces-compose-at-every-edge-with-the-measured-state-and-owner
                   (a (s260-exp-prefix-before-final-pin segment)) (b (list (car (last segment))))
                   (prior (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge origin) (rom (s260-trained-tensors)) (s running) (ghost launch-observer)))
           :in-theory (union-theories '(atom endp) (theory 'minimal-theory))))
  :rule-classes nil)

; Extend or end the running segment when the next reference pin is processed.

(defthmd s260-reference-active-runs-compose
  (implies (natp edge)
           (equal (s260-reference-run-active-before-each-pin-p (append prefix suffix) edge rom s)
                  (and (s260-reference-run-active-before-each-pin-p prefix edge rom s)
                       (s260-reference-run-active-before-each-pin-p
                         suffix (+ edge (len prefix)) rom (s260-reference-after-pins prefix edge rom s)))))
  :hints (("Goal" :induct (s260-reference-after-pins prefix edge rom s)
           :in-theory (union-theories '(s260-reference-after-pins s260-reference-run-active-before-each-pin-p
                                        binary-append endp atom len natp nfix fix (:type-prescription len)
                                        (:e binary-+) (:e <) (:e integerp) (:e equal)
                                        acl2::commutativity-of-+ acl2::associativity-of-+ acl2::commutativity-2-of-+
                                        acl2::unicity-of-0 acl2::fold-consts-in-+ car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-live-reference-run-extends-on-a-released-pin-without-clear
  (b* ((p (list 1 rx))
       (ref (s260-reference-after-pins prefix edge rom s)))
    (implies (and (natp edge) (bitp rx)
                  (s260-reference-running-input-p prefix edge rom s)
                  (consp (acl2::tp-get :plan ref)) (not (s260-reference-cancel-p ref)))
             (s260-reference-running-input-p (append prefix (list p)) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-reference-active-runs-compose (suffix (list (list 1 rx))))
                 (:instance s260-exp-no-cancel-appends (suffix (list (list 1 rx))))
                 (:instance s260-released-inputs-split-at-any-prefix (a prefix) (b (list (list 1 rx))))
                 (:instance s260-binary-pin-histories-append (a prefix) (b (list (list 1 rx)))))
           :expand ((acl2::tp-pins-p (list (list 1 rx)))
                    (s260-released-inputs-p (list (list 1 rx)))
                    (:free (e state) (s260-model-without-cancel (list (list 1 rx)) e rom state))
                    (:free (e state) (s260-model-without-cancel nil e rom state))
                    (:free (e state) (s260-reference-run-active-before-each-pin-p (list (list 1 rx)) e rom state))
                    (:free (e state) (s260-reference-run-active-before-each-pin-p nil e rom state)))
           :in-theory (union-theories '(s260-reference-running-input-p (:e acl2::tp-pins-p)
                                        (:e s260-released-inputs-p) (:e bitp) (:e true-listp)
                                        len endp atom (:e consp) (:e len) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-run-segment-starts-in-the-original-history
  (b* ((rom (s260-trained-tensors))
       (ref (s260-reference-after-pins segment origin rom running)))
    (implies (and (s260-cached-step-origin-p launch-history launched running origin)
                  (s260-reference-running-input-p segment origin rom running))
             (and (acl2::tp-pins-p (append launch-history segment))
                  (equal ref (s260-reference-after-pins (append launch-history segment) 1 rom (acl2::tp-reset)))
                  (equal (+ origin (len segment)) (1+ (len (append launch-history segment)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
                   (history launch-history) (prefix segment)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-reference-running-input-p
                                        acl2::len-of-append acl2::associativity-of-+
                                        acl2::commutativity-of-+ acl2::commutativity-2-of-+)
                                      (theory 'minimal-theory)))))
