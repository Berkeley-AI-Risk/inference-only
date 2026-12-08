(in-package "SV")

(include-book "source-model-rotary-product-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The rotary coefficient and the ordinary scratch or scalar words are
; observed at the same issue edge. Their values then drive the existing
; eight-clock product retirement theorem.

(defthmd s260-paired-rotary-product-operands
  (let ((index (s260-rotary-argument-position pc)))
    (implies (and (s260-rotary-scratch-inputs-p pc tx)
                  (s260-fast-bus-denotes (s260-core-pin "arg0" sample) (nth 0 (cadr tx)))
                  (implies (equal index 1)
                           (s260-fast-bus-denotes (s260-core-pin "arg1" sample) (nth 1 (cadr tx))))
                  (implies (equal index 2)
                           (and (s260-fast-bus-denotes (s260-core-pin "arg1" sample) (nth 1 (cadr tx)))
                                (s260-fast-bus-denotes (s260-core-pin "arg2" sample) (nth 2 (cadr tx))))))
             (s260-product-operands sample (s260-product-code tx)
               (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :cases ((eq (car tx) :mul))
           :in-theory (union-theories '(s260-rotary-scratch-inputs-p s260-product-operands
              s260-product-code s260-product-argument s260-decoding-a-reference-word-fixes-its-unsigned-encoding
              eq (:e s14-op-code) (:e equal)) (theory 'minimal-theory)))))

(defthm s260-the-first-step-rotary-coefficient-is-on-its-selected-bus
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

    (pc (nth 2 (s260-saved-cursor ending fixed)))
    (edge (+ (len segment) (1+ owner))) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
    ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
    (sample (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model)))
 (tx (acl2::m5d-inflight rom model)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (acl2::tp-get :age model) 0)
    (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-rotary-product-site-p pc))
      (s260-fast-bus-denotes
        (nth (s260-rotary-argument-position pc) (s260-port-values (s260-operand-outputs) sample))
        (nth (s260-rotary-argument-position pc) (cadr tx)))))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
    (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
     (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
    (:instance stories260k-rtl-all-eight-rotary-products-receive-the-reference-coefficient-on-clock-three
     (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
)
    :in-theory (theory 'minimal-theory))) :rule-classes nil)

(defthmd s260-rotary-product-operands-from-the-three-observed-buses
  (b* ((args (cadr tx)) (index (s260-rotary-argument-position pc)))
    (implies (and (s260-rotary-scratch-inputs-p pc tx)
                  (equal (nth 0 buses) (s260-core-pin "arg0" sample))
                  (equal (nth 1 buses) (s260-core-pin "arg1" sample))
                  (equal (nth 2 buses) (s260-core-pin "arg2" sample))
                  (s260-fast-bus-denotes (nth index buses) (nth index args))
                  (implies (s260-exact-argument-position-p pc 0 (nth 0 args))
                           (s260-fast-bus-denotes (nth 0 buses) (nth 0 args)))
                  (implies (s260-exact-argument-position-p pc 1 (nth 1 args))
                           (s260-fast-bus-denotes (nth 1 buses) (nth 1 args))))
             (s260-product-operands sample (s260-product-code tx)
                (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :cases ((eq (car tx) :mul))
           :use (s260-paired-rotary-product-operands)
           :in-theory (union-theories
                       '(s260-rotary-scratch-inputs-p nth (:e zp) (:e binary-+) eq car-cons cdr-cons (:e equal))
                       (theory 'minimal-theory)))))

(defthm s260-a-rotary-product-with-in-range-scratch-inputs-receives-its-reference-words
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

    (pc (nth 2 (s260-saved-cursor ending fixed)))
    (edge (+ (len segment) (1+ owner))) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
    ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
    (sample (mv-nth 1 (s260-instrumented-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model)))
 (tx (acl2::m5d-inflight rom model)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (s260-retired-results-agree segment launched fixed (1+ owner) rom running) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (acl2::tp-get :age model) 0)
    (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-rotary-scratch-inputs-p pc tx))
      (s260-product-operands sample (s260-product-code tx) (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
 :hints (("Goal" :use
  ((:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 0))
    (:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 1))
    (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
    s260-the-first-step-rotary-coefficient-is-on-its-selected-bus
    (:instance s260-rotary-product-operands-from-the-three-observed-buses (buses (s260-port-values (s260-operand-outputs) (mv-nth 1 (s260-service-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))) (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (sample (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))))
   :in-theory (union-theories '(s260-rotary-scratch-inputs-p) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-reached-rotary-product-instruction-supplies-its-single-sample
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed)))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (s260-rotary-scratch-inputs-p pc tx))
            (s260-product-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    s260-a-rotary-product-with-in-range-scratch-inputs-receives-its-reference-words
)
   :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p atom eq (:e equal) (:e consp) car-cons cdr-cons)
                              (theory 'minimal-theory)))))
(defthmd s260-each-prefix-of-a-reached-rotary-product-has-correct-issue-inputs
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (s260-rotary-scratch-inputs-p pc tx)) (s260-product-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use ((:instance s260-a-short-prefix-does-not-sample-product-inputs (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-reached-rotary-product-instruction-supplies-its-single-sample (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))))

(defthm s260-a-reached-rotary-product-retires-correctly-when-its-other-operands-fit
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (s260-product-input-widths-p tx) (s260-rotary-scratch-inputs-p pc tx)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-each-prefix-of-a-reached-rotary-product-has-correct-issue-inputs

   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
     (pins slot) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history)))))))
   :in-theory (union-theories '(s260-rotary-scratch-inputs-p) (theory 'minimal-theory)))) :rule-classes nil)

(defthm stories260k-rtl-the-eight-reached-rotary-products-retire-the-trained-reference-result
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model)
          (s260-rotary-product-site-p pc) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-rotary-product-retires-correctly-when-its-other-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-live-rotary-product-inputs-have-the-storage-and-multiplier-widths
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
