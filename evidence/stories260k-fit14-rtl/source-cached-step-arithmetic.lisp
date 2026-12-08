(in-package "SV")

(include-book "source-cached-step-slot-retirement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cached-step-exponential-safety" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

; Fix the launch facts shared by all instructions in the accepted STEP.

; The physical and reference tape agree at every address used by the RTL.

(defun-sk s260-tape-words-agree-p (prior model)
  (forall probe
    (implies (unsigned-byte-p 11 probe)
             (s260-known-tape-word-p probe prior model))))

(defthmd s260-a-live-cursor-selects-a-word-of-an-agreeing-tape
  (b* ((q (s260-saved-cursor prior fixed)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-tape-words-agree-p initial running))
             (s260-known-tape-word-p (nth 8 q) initial running)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor prior fixed)) (n (1+ (nth 9 (s260-saved-cursor prior fixed)))))
                 (:instance s260-tape-words-agree-p-necc
                   (prior initial) (model running) (probe (nth 8 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model)
                                      (theory 'minimal-theory)))))

(defund s260-cached-ready-slot-entry (prior fixed rom s)
  (b* (((mv & sample &) (s260-instrumented-rise prior '(1 1) fixed)))
    (and (s260-ready-slot-entry prior fixed rom s) (s260-exp-safe-sample-p sample))))

(defund s260-cached-step-origin-p (history launched running origin)
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (start (nfix (acl2::tp-get :cached running)))
       (count (- (len (acl2::tp-get :tape running)) start)))
    (and (acl2::tp-pins-p history)
         (equal origin (1+ (len history)))
         (equal running (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
         (s260-cached-ready-slot-entry launched fixed rom running)
         (s260-cold-service-cursor running nil)
         (s260-last-position-agrees-with-tape launched fixed running)
         (s260-tape-words-agree-p launched running)
         (s260-cached-prefix-agrees-p launched running)
         (posp count)
         (equal (acl2::tp-get :plan running) (acl2::tp-plan start count))
         (equal (nfix (acl2::tp-get :index running)) 0)
         (equal (nth 9 (s260-saved-cursor launched fixed)) (1- (+ start count))))))

; Join the actual pin history and recover its next live slot boundary.

(defthmd s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
  (b* ((rom (s260-trained-tensors))
       (running (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
    (implies (and (acl2::tp-pins-p history) (acl2::tp-pins-p prefix)
                  (equal origin (1+ (len history))))
             (and (acl2::tp-pins-p (append history prefix))
                  (equal (s260-reference-after-pins prefix origin rom running)
                         (s260-reference-after-pins (append history prefix) 1 rom (acl2::tp-reset))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-binary-pin-histories-append (a history) (b prefix))
                 (:instance s260-reference-physical-pins-join
                   (a history) (b prefix) (edge 1) (rom (s260-trained-tensors)) (s (acl2::tp-reset))))
           :in-theory (union-theories '((:e natp) acl2::commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-complete-cached-slot-leaves-a-ready-live-boundary
  (b* ((after (s260-state-after-pins slot prior fixed))
       (model (s260-reference-after-pins slot edge rom s))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-matching-running-prefix-p slot prior fixed edge rom s)
                  (equal (len slot) (acl2::tp-slot (car tx)))
                  (s260-slot-control-position (len slot) tx after fixed rom model)
                  (s260-idle-arithmetic-units-p after fixed)
                  (consp (acl2::tp-get :plan model)))
             (s260-ready-slot-entry after fixed rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-compute-segments-join-at-a-live-reference-boundary (a slot) (b nil)))
           :expand ((:free (prior fixed) (s260-compute-segment-p nil prior fixed)))
           :in-theory (union-theories '(s260-slot-control-position s260-ready-slot-entry
                                        s260-matching-running-prefix-p endp atom (:e endp))
                                      (theory 'minimal-theory)))))

; Extend a matching prefix by one complete or partial slot.

(defthmd s260-a-ready-cached-slot-executes-matching-arithmetic
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (size (s260-next-instruction-size segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (next (s260-state-after-pins slot here fixed))
       (model (s260-reference-after-pins slot edge rom s)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p slot here fixed edge rom s)
                  (<= (len slot) size))
             (and (s260-matching-running-prefix-p slot here fixed edge rom s)
                  (s260-slot-control-position (len slot) tx next fixed rom model)
                  (implies (equal (len slot) size) (s260-idle-arithmetic-units-p next fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history
                   (prefix segment))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance s260-a-live-cursor-selects-a-word-of-an-agreeing-tape
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (model (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (initial launched))
                 (:instance stories260k-rtl-every-cached-instruction-prefix-executes-and-retires-correctly
                   (history (append history segment)) (prefix segment) (initial launched) (s running)
                   (count (- (len (acl2::tp-get :tape running)) (nfix (acl2::tp-get :cached running))))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry
                                        s260-ready-slot-entry s260-idle-arithmetic-units-p
                                        s260-uninterrupted-running-input-p s260-next-instruction-size
                                        s260-matching-running-prefix-p posp natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-an-executed-cached-slot-leaves-exponential-safety
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (size (s260-next-instruction-size segment origin rom running))
       (next (s260-state-after-pins slot here fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-matching-running-prefix-p slot here fixed edge rom s)
                  (<= (len slot) size))
             (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise next '(1 1) fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-segment-is-an-extension-of-the-original-reference-history (prefix segment))
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior launched) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (edge origin) (s running))
                 (:instance stories260k-rtl-each-cached-instruction-prefix-preserves-exponential-safety
                   (history (append history segment)) (prefix segment) (initial launched) (s running)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry
                                        s260-ready-slot-entry s260-next-instruction-size s260-matching-running-prefix-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
    (implies (s260-cached-step-origin-p history launched running origin)
             (and (natp origin)
                  (s260-cached-ready-slot-entry launched fixed rom running)
                  (s260-core-matches-running-model launched fixed running rom))))
  :hints (("Goal" :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry
                                              s260-ready-slot-entry natp (:type-prescription len))
                                            (theory 'minimal-theory)))))

(defthmd s260-a-ready-cached-slot-extends-the-matching-prefix
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (edge (+ origin (len segment)))
       (size (s260-next-instruction-size segment origin rom running))
       (new (append segment slot))
       (next (s260-state-after-pins new launched fixed))
       (model (s260-reference-after-pins new origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p slot here fixed edge rom s)
                  (<= (len slot) size))
             (and (s260-matching-running-prefix-p new launched fixed origin rom running)
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise next '(1 1) fixed)))
                  (implies (and (equal (len slot) size) (consp (acl2::tp-get :plan model)))
                           (s260-cached-ready-slot-entry next fixed rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                 s260-a-ready-cached-slot-executes-matching-arithmetic
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 s260-an-executed-cached-slot-leaves-exponential-safety
                 (:instance s260-a-complete-cached-slot-leaves-a-ready-live-boundary
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-matching-prefixes-join-at-a-live-reference-boundary
                   (a segment) (b slot) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-cached-ready-slot-entry
                                        s260-ready-slot-entry s260-idle-arithmetic-units-p

                                        s260-state-after-two-pin-segments
                                        s260-reference-physical-pins-join s260-next-instruction-size (:type-prescription len))
                                      (theory 'minimal-theory)))))

; Split the released history at actual instruction boundaries.

(defthmd s260-next-cached-slot-is-ready-after-a-complete-instruction
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (n (s260-next-instruction-size segment origin rom running))
       (slot (take n following))
       (rest (nthcdr n following))
       (new (append segment slot)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (true-listp segment)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-cached-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p (append segment following) launched fixed origin rom running)
                  (< n (len following)))
             (and (true-listp new)
                  (equal (append new rest) (append segment following))
                  (s260-matching-running-prefix-p new launched fixed origin rom running)
                  (s260-cached-ready-slot-entry (s260-state-after-pins new launched fixed) fixed rom
                                               (s260-reference-after-pins new origin rom running)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-next-instruction-size-is-positive (prefix segment) (rom (s260-trained-tensors)))
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b following) (prior launched) (edge origin)
                   (s running) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-uninterrupted-input-cuts-at-a-proper-clock-count
                   (pins following) (n (s260-next-instruction-size segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-ready-cached-slot-extends-the-matching-prefix
                   (slot (take (s260-next-instruction-size segment origin (s260-trained-tensors) running) following))))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry s260-ready-slot-entry
                                        s260-state-after-two-pin-segments s260-reference-physical-pins-join
                                        acl2::associativity-of-append acl2::true-listp-append
                                        (:type-prescription len) (:e equal) natp)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-final-cached-slot-completes-the-matching-prefix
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
             (and (s260-matching-running-prefix-p whole launched fixed origin rom running)
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-uninterrupted-running-input-splits
                   (a segment) (b following) (prior launched) (edge origin)
                   (s running) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-ready-cached-slot-extends-the-matching-prefix (slot following)))
           :in-theory (union-theories '(s260-cached-step-origin-p natp (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-retirements-agree-through-any-uninterrupted-cached-continuation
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
             (and (s260-matching-running-prefix-p whole launched fixed origin rom running)
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed))))))
  :hints (("Goal" :induct (s260-instruction-history-induct following segment origin (s260-trained-tensors) running)
           :in-theory (union-theories '(s260-instruction-history-induct) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s260-next-cached-slot-is-ready-after-a-complete-instruction)
           :in-theory (theory 'minimal-theory))
          ("Subgoal *1/1" :use (s260-a-final-cached-slot-completes-the-matching-prefix)
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-a-cached-step-retires-every-reference-result-and-matches-commit-timing
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (after (s260-state-after-pins segment launched fixed)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (and (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (equal (s260-core-done-bits segment launched fixed)
                         (s260-model-commit-bits segment origin rom running))
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-empty-prefix-matches
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-retirements-agree-through-any-uninterrupted-cached-continuation
                   (segment nil) (following segment))
                 (:instance s260-source-done-and-model-commit-streams
                   (rom (s260-trained-tensors)) (prior launched) (s running)
                   (pins segment) (edge origin) (fixed (s260-source-configuration))))
           :expand ((append nil segment)
                    (:free (launched fixed) (s260-state-after-pins nil launched fixed))
                    (:free (origin rom running) (s260-reference-after-pins nil origin rom running)))
           :in-theory (union-theories '(s260-cached-step-origin-p s260-cached-ready-slot-entry
                                        s260-ready-slot-entry s260-matching-running-prefix-p
                                        s260-uninterrupted-running-input-p
                                        (:e true-listp) (:e endp) endp atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
