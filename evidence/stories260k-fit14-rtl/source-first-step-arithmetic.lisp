(in-package "SV")

(include-book "source-first-step-slot-retirement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

; A completion on the final clock is allowed. Any following clock belongs to a
; different phase and is not part of this running segment.
(defun s260-reference-run-active-before-each-pin-p (pins edge rom s)
  (if (endp pins) t
    (b* (((mv next & &) (acl2::tp-cycle (car pins) edge rom s)))
      (and (consp (acl2::tp-get :plan s))
           (s260-reference-run-active-before-each-pin-p (cdr pins) (1+ (nfix edge)) rom next)))))

(defthmd s260-reference-run-active-on-the-first-pin
  (implies (and (consp pins) (s260-reference-run-active-before-each-pin-p pins edge rom s))
           (consp (acl2::tp-get :plan s)))
  :hints (("Goal" :expand ((s260-reference-run-active-before-each-pin-p pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

(defthmd s260-reference-active-run-splits
  (implies (and (natp edge) (s260-reference-run-active-before-each-pin-p (append a b) edge rom s))
           (and (s260-reference-run-active-before-each-pin-p a edge rom s)
                (s260-reference-run-active-before-each-pin-p
                  b (+ edge (len a)) rom (s260-reference-after-pins a edge rom s))))
  :hints (("Goal" :induct (s260-compute-model-induct a prior fixed edge rom s)
           :in-theory (e/d (s260-compute-model-induct s260-reference-run-active-before-each-pin-p
                            s260-reference-after-pins binary-append len endp natp nfix)
                          (acl2::tp-get acl2::tp-cycle s260-service-rise)))))

(defthmd s260-clear-free-history-splits
  (implies (s260-released-before-clear-p (append a b) prior fixed)
           (and (s260-released-before-clear-p a prior fixed)
                (s260-released-before-clear-p b (s260-state-after-pins a prior fixed) fixed)))
  :hints (("Goal" :induct (s260-state-after-pins a prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-released-before-clear-p
                                       s260-same-service-state binary-append endp atom
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-compute-segments-join-at-a-live-reference-boundary
  (b* ((after (s260-state-after-pins a prior fixed))
       (model (s260-reference-after-pins a edge rom s)))
    (implies (and (acl2::tp-pins-p a) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-segment-p a prior fixed)
                  (s260-model-without-cancel a edge rom s) (consp (acl2::tp-get :plan model))
                  (s260-compute-segment-p b after fixed))
             (and (s260-compute-segment-p (append a b) prior fixed)
                  (s260-core-matches-running-model after fixed model rom))))
  :hints (("Goal" :induct (s260-compute-model-induct a prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr a)))
           :use ((:instance s260-nonterminal-reference-tape-holds-at-a-binary-running-pin (p (car a)))
                 (:instance s260-first-run-done-at-pair (p (car a))))
           :expand ((append a b) (acl2::tp-pins-p a) (s260-compute-segment-p a prior fixed)
                    (s260-model-without-cancel a edge rom s)
                    (s260-state-after-pins a prior fixed) (s260-reference-after-pins a edge rom s)
                    (s260-reference-after-pins (cdr a) (1+ (nfix edge)) rom
                                              (mv-nth 0 (acl2::tp-cycle (car a) edge rom s)))
                    (:free (x y) (s260-compute-segment-p (cons x y) prior fixed)))
           :in-theory (union-theories '(s260-same-service-state endp atom
                                       car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((append a b) (s260-state-after-pins a prior fixed)
                                   (s260-reference-after-pins a edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; Compose verified instructions using only the premises about the inputs.

(defund s260-uninterrupted-running-input-p (pins prior fixed edge rom s)
  (and (acl2::tp-pins-p pins)
       (s260-released-before-clear-p pins prior fixed)
       (s260-model-without-cancel pins edge rom s)
       (s260-reference-run-active-before-each-pin-p pins edge rom s)))

(defthmd s260-binary-pin-histories-append
  (implies (and (acl2::tp-pins-p a) (acl2::tp-pins-p b))
           (acl2::tp-pins-p (append a b)))
  :hints (("Goal" :induct (len a)
           :in-theory (union-theories '(acl2::tp-pins-p len endp atom binary-append
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-uninterrupted-running-input-splits
  (b* ((after (s260-state-after-pins a prior fixed))
       (model (s260-reference-after-pins a edge rom s)))
    (implies (and (natp edge) (true-listp a)
                  (s260-uninterrupted-running-input-p (append a b) prior fixed edge rom s))
             (and (s260-uninterrupted-running-input-p a prior fixed edge rom s)
                  (s260-uninterrupted-running-input-p b after fixed (+ edge (len a)) rom model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pins-in-each-part s260-clear-free-history-splits
                 s260-correct-retirements-and-no-cancel-through-a-joined-history
                 s260-reference-active-run-splits)
           :in-theory (union-theories '(s260-uninterrupted-running-input-p) (theory 'minimal-theory)))))

(defthmd s260-uninterrupted-input-leaves-a-live-boundary-before-any-suffix
  (b* ((model (s260-reference-after-pins a edge rom s)))
    (implies (and (natp edge) (true-listp a) (consp b)
                  (s260-uninterrupted-running-input-p (append a b) prior fixed edge rom s))
             (consp (acl2::tp-get :plan model))))
  :hints (("Goal" :use (s260-uninterrupted-running-input-splits
                 (:instance s260-reference-run-active-on-the-first-pin
                   (pins b) (s (s260-reference-after-pins a edge rom s)) (edge (+ edge (len a)))))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p) (theory 'minimal-theory)))))

(defthmd s260-matching-prefixes-join-at-a-live-reference-boundary
  (b* ((after (s260-state-after-pins a prior fixed))
       (model (s260-reference-after-pins a edge rom s)))
    (implies (and (natp edge) (s260-core-matches-running-model prior fixed s rom)
                  (s260-matching-running-prefix-p a prior fixed edge rom s)
                  (consp (acl2::tp-get :plan model))
                  (s260-matching-running-prefix-p b after fixed (+ edge (len a)) rom model))
             (s260-matching-running-prefix-p (append a b) prior fixed edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-compute-segments-join-at-a-live-reference-boundary
                 s260-correct-retirements-and-no-cancel-through-a-joined-history
                 s260-binary-pin-histories-append)
           :in-theory (union-theories '(s260-matching-running-prefix-p) (theory 'minimal-theory)))))

(defthmd s260-a-ready-first-run-slot-executes-matching-arithmetic
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running)) (edge (+ origin (len segment))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p slot here fixed edge rom s)
                  (<= (len slot) (s260-next-instruction-size segment origin rom running)))
             (s260-matching-running-prefix-p slot here fixed edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-every-reached-first-step-instruction-prefix-executes-with-correct-retirement
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                                        s260-ready-slot-entry s260-uninterrupted-running-input-p
                                        s260-next-instruction-size acl2::commutativity-of-+ acl2::associativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-ready-first-run-slot-extends-the-matching-prefix
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running)) (edge (+ origin (len segment))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p slot here fixed edge rom s)
                  (<= (len slot) (s260-next-instruction-size segment origin rom running)))
             (s260-matching-running-prefix-p (append segment slot) launched fixed origin rom running)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-ready-first-run-slot-executes-matching-arithmetic
                 s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-matching-prefixes-join-at-a-live-reference-boundary
                   (a segment) (b slot) (prior launched) (edge origin)
                   (rom (s260-trained-tensors)) (s running) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-ready-slot-entry) (theory 'minimal-theory)))))

; A complete instruction establishes the next instruction boundary.

(defthmd s260-clear-free-inputs-are-released
  (implies (s260-released-before-clear-p pins prior fixed) (s260-released-inputs-p pins))
  :hints (("Goal" :induct (s260-state-after-pins pins prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-released-before-clear-p
                                       s260-released-inputs-p s260-same-service-state endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-binary-pin-history-is-a-true-list
  (implies (acl2::tp-pins-p pins) (true-listp pins))
  :hints (("Goal" :induct (len pins)
           :in-theory (union-theories '(acl2::tp-pins-p true-listp len endp atom) (theory 'minimal-theory)))))

(defthmd s260-uninterrupted-input-cuts-at-a-proper-clock-count
  (b* ((left (take n pins)) (right (nthcdr n pins)))
    (implies (and (natp edge) (natp n) (< n (len pins))
                  (s260-uninterrupted-running-input-p pins prior fixed edge rom s))
             (and (true-listp left) (consp right) (equal (len left) n)
                  (equal (append left right) pins)
                  (s260-uninterrupted-running-input-p left prior fixed edge rom s)
                  (consp (acl2::tp-get :plan (s260-reference-after-pins left edge rom s))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-clear-free-inputs-are-released s260-released-pin-prefix-split
                 (:instance s260-binary-pin-history-is-a-true-list (pins (take n pins)))
                 (:instance s260-pin-count-and-nonempty-suffix (right (nthcdr n pins)))
                 (:instance s260-uninterrupted-running-input-splits (a (take n pins)) (b (nthcdr n pins)))
                 (:instance s260-uninterrupted-input-leaves-a-live-boundary-before-any-suffix
                   (a (take n pins)) (b (nthcdr n pins))))
           :in-theory (union-theories '(s260-uninterrupted-running-input-p) (theory 'minimal-theory)))))

(defthmd s260-a-complete-matching-slot-leaves-a-ready-entry-when-the-model-is-still-running
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running)) (edge (+ origin (len segment)))
       (model (s260-reference-after-pins slot edge rom s))
       (new (append segment slot)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-matching-running-prefix-p slot here fixed edge rom s)
                  (equal (len slot) (s260-next-instruction-size segment origin rom running))
                  (consp (acl2::tp-get :plan model)))
             (s260-ready-slot-entry (s260-state-after-pins new launched fixed) fixed rom
                                    (s260-reference-after-pins new origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 s260-nonempty-instruction-prefix-finishes-only-at-the-slot-boundary
                 (:instance s260-compute-segments-join-at-a-live-reference-boundary
                   (a slot) (b nil) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))))
           :expand ((:free (prior fixed) (s260-compute-segment-p nil prior fixed)))
           :in-theory (union-theories '(s260-ready-slot-entry s260-matching-running-prefix-p
                                       s260-state-after-two-pin-segments s260-reference-physical-pins-join
                                       (:e equal) (:e endp) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-next-first-run-slot-is-ready-after-executing-a-complete-slot
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (n (s260-next-instruction-size segment origin rom running))
       (slot (take n following)) (rest (nthcdr n following)) (new (append segment slot)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p (append segment following) launched fixed origin rom running)
                  (< n (len following)))
             (and (true-listp new) (equal (append new rest) (append segment following))
                  (s260-matching-running-prefix-p new launched fixed origin rom running)
                  (s260-ready-slot-entry (s260-state-after-pins new launched fixed) fixed rom
                                         (s260-reference-after-pins new origin rom running)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-next-instruction-size-is-positive (prefix segment) (rom (s260-trained-tensors)))
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b following) (prior launched) (edge origin)
                   (s running) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-uninterrupted-input-cuts-at-a-proper-clock-count
                   (pins following) (n (s260-next-instruction-size segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-a-ready-first-run-slot-executes-matching-arithmetic
                   (slot (take (s260-next-instruction-size segment origin (s260-trained-tensors) running) following)))
                 (:instance s260-a-ready-first-run-slot-extends-the-matching-prefix
                   (slot (take (s260-next-instruction-size segment origin (s260-trained-tensors) running) following)))
                 (:instance s260-a-complete-matching-slot-leaves-a-ready-entry-when-the-model-is-still-running
                   (slot (take (s260-next-instruction-size segment origin (s260-trained-tensors) running) following))))
           :in-theory (union-theories '(acl2::associativity-of-append acl2::true-listp-append
                                       (:type-prescription len) (:e equal) natp)
                                      (theory 'minimal-theory)))))

; Induct on the instruction count from the accepted first STEP.

(defthmd s260-a-final-first-run-slot-completes-the-matching-prefix
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (<= (len following) (s260-next-instruction-size segment origin rom running)))
             (s260-matching-running-prefix-p whole launched fixed origin rom running)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-uninterrupted-running-input-splits
                   (a segment) (b following) (prior launched) (edge origin)
                   (s running) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-ready-first-run-slot-extends-the-matching-prefix (slot following)))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-retirements-agree-through-any-uninterrupted-first-run-continuation
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (here (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (whole (append segment following)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-ready-slot-entry here fixed rom s)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running))
             (s260-matching-running-prefix-p whole launched fixed origin rom running)))
  :hints (("Goal" :induct (s260-instruction-history-induct following segment origin (s260-trained-tensors) running)
           :in-theory (union-theories '(s260-instruction-history-induct) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use (s260-next-first-run-slot-is-ready-after-executing-a-complete-slot)
           :in-theory (theory 'minimal-theory))
          ("Subgoal *1/1" :use (s260-a-final-first-run-slot-completes-the-matching-prefix)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-first-run-empty-prefix-matches
  (s260-matching-running-prefix-p nil launched fixed origin rom running)
  :hints (("Goal" :expand ((s260-compute-segment-p nil launched fixed)
                             (s260-model-without-cancel nil origin rom running)
                             (s260-retired-results-agree nil launched fixed origin rom running))
           :in-theory (union-theories '(s260-matching-running-prefix-p
                                        (:e acl2::tp-pins-p) (:e endp) endp atom)
                                            (theory 'minimal-theory)))))

(defthmd s260-first-run-matches-without-assumed-retirements
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-uninterrupted-running-input-p segment launched fixed origin rom running))
             (s260-matching-running-prefix-p segment launched fixed origin rom running)))
  :hints (("Goal" :use (s260-first-run-origin-is-a-ready-slot-entry
                 (:instance s260-first-run-empty-prefix-matches
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-retirements-agree-through-any-uninterrupted-first-run-continuation
                   (segment nil) (following segment)))
           :expand ((append nil segment)
                    (:free (launched fixed) (s260-state-after-pins nil launched fixed))
                    (:free (origin rom running) (s260-reference-after-pins nil origin rom running)))
           :in-theory (union-theories '((:e true-listp) (:e endp) endp atom) (theory 'minimal-theory)))))

(defthm stories260k-rtl-an-uninterrupted-first-step-retires-every-reference-result-and-matches-commit-timing
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (edge (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-released-before-clear-p segment launched fixed)
                  (s260-model-without-cancel segment edge rom running)
                  (s260-reference-run-active-before-each-pin-p segment edge rom running))
             (and (s260-compute-segment-p segment launched fixed)
                  (s260-retired-results-agree segment launched fixed edge rom running)
                  (equal (s260-core-done-bits segment launched fixed)
                         (s260-model-commit-bits segment edge rom running)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-matches-without-assumed-retirements
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))))
                 (:instance stories260k-rtl-after-the-first-step-every-done-bit-on-an-uninterrupted-fault-free-run-equals-the-model-commit-bit
                   (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p
                                       s260-matching-running-prefix-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
