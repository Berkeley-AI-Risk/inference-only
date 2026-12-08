(in-package "SV")

(include-book "source-iterative-slot-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-slot-entry-invariant-from-physical-idle
 (b* ((tx (acl2::m5d-inflight rom s)) (cold (s260-saved-engine (s260-transaction-engine tx) prior fixed)))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
                (s260-typed-idle-unit (s260-transaction-engine tx) cold))
    (s260-iterative-slot-invariant 0 tx cold prior fixed rom s)))
 :hints (("Goal" :in-theory (union-theories '(s260-iterative-slot-invariant s260-unit-follows-transaction
      s260-scheduled-state-before-first-clock (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-first-two-iterative-clocks-get-permission-from-the-actual-slot
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (pins (list* p0 p1 rest))
       ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) (pre1 (mv-nth 1 (s260-service-rise s1 p1 fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-valid-slot-transaction-p tx)
           (s260-iterative-slot-invariant 0 tx cold prior fixed rom s) (s260-released-before-clear-p pins prior fixed)
           (s260-model-without-cancel pins edge rom s))
    (and (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
         (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1)))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-iterative-slot-invariant-preserved-on-a-pin-pair (age 0) (p (list 1 fetch-rx)))
    (:instance s260-iterative-slot-invariant-preserved-on-a-pin-pair (age 1) (p (list 1 wait-rx)) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))) (edge (1+ (nfix edge))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
   :expand ((:free (a c) (s260-released-before-clear-p (cons a c) prior fixed))
        (:free (a c) (s260-released-before-clear-p (cons a c) (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) fixed))
        (:free (a c) (s260-model-without-cancel (cons a c) edge rom s))
        (:free (a c) (s260-model-without-cancel (cons a c) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
   :in-theory (union-theories '(s260-issue-data-on-this-clock endp atom true-listp len (:e consp) (:e true-listp) (:e len)
         (:e natp) (:e <) (:e equal) (:e bitp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-last-125-slot-clocks-require-no-additional-operand-assumption
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx)) (pins (list* p0 p1 p2 tail))
      (s1 (mv-nth 0 (s260-service-rise prior p0 fixed))) (s2 (mv-nth 0 (s260-service-rise s1 p1 fixed)))
      (req (mv-nth 1 (s260-instrumented-rise s2 p2 fixed))) (engine (s260-transaction-engine tx)))
  (implies (and (equal (s260-unit-x engine req) (s260-transaction-request-value tx))
                (equal (s260-unit-d engine req) (s260-transaction-request-denominator tx)))
    (s260-issue-data-in-slot pins prior fixed tx 0)))
 :hints (("Goal" :expand ((:free (a c st age) (s260-issue-data-in-slot (cons a c) st fixed tx age)))
   :in-theory (union-theories '(s260-remaining-slot-data-after-issue-is-unrestricted s260-issue-data-on-this-clock
          s260-same-service-state (:e binary-+) (:e equal) (:e natp) (:e <) (:e consp) atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-three-released-pins-observed-at-start-of-a-slot
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx)) (pins (list* p0 p1 p2 tail))
      (s1 (mv-nth 0 (s260-service-rise prior p0 fixed))) (s2 (mv-nth 0 (s260-service-rise s1 p1 fixed)))
      (pre2 (mv-nth 1 (s260-service-rise s2 p2 fixed))))
 (implies (and (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed))
      (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (s260-pin "clear" pre2) 0))))
 :hints (("Goal" :expand ((:free (a c st) (s260-released-before-clear-p (cons a c) st fixed))
                          (:free (a c) (acl2::tp-pins-p (cons a c))))
  :in-theory (union-theories '(endp atom (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm s260-a-reached-iterative-slot-starts-aligned-and-receives-the-right-data-without-a-new-fault-premise
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

       (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (engine (s260-transaction-engine tx))
       (cold (s260-saved-engine engine ending fixed)) (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
     (member-eq (car tx) '(:div :isqrt)) (equal (acl2::tp-get :age model) 0) (s260-typed-idle-unit engine cold)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model))
     (and (s260-valid-slot-transaction-p tx) (s260-iterative-slot-invariant 0 tx cold ending fixed rom model)
          (s260-issue-data-in-slot slot ending fixed tx 0))))
 :hints (("Goal" :do-not '(preprocess) :use (
     s260-every-slow-transaction-reached-on-the-trained-first-run-is-valid-for-the-unit
     (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
     (:instance s260-slot-entry-invariant-from-physical-idle (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
     (:instance s260-three-released-pins-observed-at-start-of-a-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
     (:instance s260-first-two-iterative-clocks-get-permission-from-the-actual-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (edge (+ (len segment) (1+ (1+ (len history))))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (cold (s260-saved-engine (s260-transaction-engine (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (rest (cons (list 1 issue-rx) tail)))
     stories260k-rtl-the-iterative-unit-sees-request-valid-and-reference-data-and-takes-its-issue-transition-after-correct-earlier-retirements
     (:instance s260-last-125-slot-clocks-require-no-additional-operand-assumption (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
   :in-theory (union-theories '(nfix natp (:type-prescription len) (:e equal) (:e binary-+)) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-first-three-released-pairs-reconstruct-the-slot
 (implies (and (consp slot) (consp (cdr slot)) (consp (cddr slot))
               (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed))
    (equal (list* (list 1 (cadar slot)) (list 1 (cadadr slot)) (list 1 (cadr (caddr slot))) (cdddr slot)) slot))
 :hints (("Goal" :do-not '(preprocess)
     :use ((:instance s260-binary-pin-is-a-pair (p (car slot))) (:instance s260-binary-pin-is-a-pair (p (cadr slot)))
           (:instance s260-binary-pin-is-a-pair (p (caddr slot))))
     :expand ((acl2::tp-pins-p slot) (acl2::tp-pins-p (cdr slot)) (acl2::tp-pins-p (cddr slot))
              (:free (st) (s260-released-before-clear-p slot st fixed))
              (:free (st) (s260-released-before-clear-p (cdr slot) st fixed))
              (:free (st) (s260-released-before-clear-p (cddr slot) st fixed)))
   :in-theory (union-theories '(cons-equal acl2::car-cdr-elim endp atom car-cons cdr-cons (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-at-most-two-clocks-do-not-reach-the-iterative-issue-age
 (implies (atom (cddr slot)) (s260-issue-data-in-slot slot prior fixed tx 0))
 :hints (("Goal" :cases ((consp slot) (consp (cdr slot)))
     :expand ((s260-issue-data-in-slot slot prior fixed tx 0)
          (:free (st) (s260-issue-data-in-slot (cdr slot) st fixed tx 1))
          (:free (st) (s260-issue-data-in-slot (cddr slot) st fixed tx 2)))
     :in-theory (union-theories '(s260-issue-data-on-this-clock atom (:e equal) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-third-pair-implies-first-two-pairs
 (implies (consp (cddr slot)) (and (consp slot) (consp (cdr slot)))))
(defthm s260-every-iterative-slot-prefix-supplies-its-single-needed-operand-sample
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

       (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (engine (s260-transaction-engine tx))
       (cold (s260-saved-engine engine ending fixed)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
     (member-eq (car tx) '(:div :isqrt)) (equal (acl2::tp-get :age model) 0) (s260-typed-idle-unit engine cold)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model))
     (and (s260-valid-slot-transaction-p tx) (s260-iterative-slot-invariant 0 tx cold ending fixed rom model)
          (s260-issue-data-in-slot slot ending fixed tx 0))))
 :hints (("Goal" :cases ((consp (cddr slot))) :do-not '(preprocess)
   :use (s260-every-slow-transaction-reached-on-the-trained-first-run-is-valid-for-the-unit
     (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
     (:instance s260-slot-entry-invariant-from-physical-idle (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
     (:instance s260-at-most-two-clocks-do-not-reach-the-iterative-issue-age (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
     (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
     (:instance s260-a-reached-iterative-slot-starts-aligned-and-receives-the-right-data-without-a-new-fault-premise
        (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
   :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-offset-zero-at-any-slot-length
 (equal (+ 0 (len pins)) (len pins)))
(defthm stories260k-rtl-every-prefix-of-a-reached-divider-or-square-root-slot-is-fault-free-and-the-complete-slot-retires-the-reference-result-from-typed-idle
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

       (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (engine (s260-transaction-engine tx))
       (cold (s260-saved-engine engine ending fixed)) (n (len slot)) (after (s260-state-after-pins slot ending fixed))
        (next-model (s260-reference-after-pins slot edge rom model)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
     (member-eq (car tx) '(:div :isqrt)) (equal (acl2::tp-get :age model) 0) (s260-typed-idle-unit engine cold)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= n 128))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-unit-follows-transaction after fixed tx n cold)
         (if (equal n 128)
            (s260-typed-idle-unit engine (s260-saved-engine engine after fixed))
           (and (s260-core-matches-running-model after fixed next-model rom)
                (equal (acl2::tp-get :age next-model) n) (equal (acl2::m5d-inflight rom next-model) tx))))))
 :hints (("Goal" :do-not '(preprocess) :use
   (s260-every-iterative-slot-prefix-supplies-its-single-needed-operand-sample
    (:instance s260-iterative-slot-trace-preserves-the-controller-retirements-and-arithmetic-state
         (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (edge (+ (len segment) (1+ (1+ (len history))))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (age 0) (cold (s260-saved-engine (s260-transaction-engine (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (pins slot)))
    :in-theory (union-theories '(s260-iterative-slot-invariant s260-offset-zero-at-any-slot-length (:e equal) (:e natp)) (theory 'minimal-theory)))) :rule-classes nil)
