(in-package "SV")

(include-book "source-first-step-exponential-range" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-exponential-retirement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Carry the range invariant through the two intake edges of the current
; lookup and use the resulting controller status in the retirement proof.

(defthmd s260-permitted-fetch-and-wait-carry-exponential-safety-to-issue
  (b* ((fixed (s260-source-configuration))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       ((mv next pre0 &) (s260-service-rise prior p0 fixed))
       ((mv after-two pre1 &) (s260-service-rise next p1 fixed))
       ((mv after-fetch & &) (acl2::tp-cycle p0 edge rom s))
       ((mv & before &) (s260-instrumented-rise prior '(1 1) fixed))
       ((mv & wait &) (s260-instrumented-rise next p1 fixed))
       ((mv & issue &) (s260-service-rise after-two p2 fixed)))
    (implies (and (bitp fetch-rx) (bitp wait-rx)
                  (equal (acl2::tp-get :age s) 0)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-core-matches-running-model next fixed after-fetch rom)
                  (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
                  (s260-exp-safe-sample-p before) (unsigned-byte-p 64 (s260-core-pin "arg0" wait)))
             (equal (s260-core-pin "exp_range" issue) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-safe-observation-ignores-the-released-rx
                   (fixed (s260-source-configuration)) (rx fetch-rx))
                 (:instance stories260k-rtl-a-permitted-running-edge-preserves-exponential-safety
                   (rx fetch-rx) (next-rx wait-rx))
                 (:instance stories260k-rtl-a-permitted-running-edge-preserves-exponential-safety
                   (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))) (rx wait-rx) (next-rx issue-rx))
                 (:instance s260-a-safe-exponential-sample-clears-the-controller-range-input
                   (prior (mv-nth 0 (s260-service-rise
                           (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                           (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-same-service-state (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-reached-lookup-three-clock-prefix-has-a-clear-range-input
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (edge (+ (len segment) (1+ owner)))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 48) (equal pc 76))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-exponential-range-clear-at-issue-p slot ending fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-first-step-correct-retirements-preserve-exponential-safety-through-every-permitted-prefix
                 (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 s260-first-step-exponential-sites-supply-the-signed-reference-scalar-on-clock-two
                 (:instance s260-signed-scalar-word-decodes-to-its-reference-integer
                   (value (cadr (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))))
                 (:instance s260-permitted-fetch-and-wait-carry-exponential-safety-to-issue
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history)))))))
           :in-theory (union-theories '(s260-exponential-range-clear-at-issue-p s260-same-service-state
                                       (:e equal) (:e consp) (:e atom) (:e car) (:e cdr) car-cons cdr-cons atom)
                                      (theory 'minimal-theory)))))


(defthmd s260-each-reached-lookup-prefix-has-clear-range-at-issue
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (or (equal pc 48) (equal pc 76))) (s260-exponential-range-clear-at-issue-p slot ending fixed)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use (
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-reached-lookup-three-clock-prefix-has-a-clear-range-input (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs
                                      s260-exponential-range-clear-at-issue-p) (theory 'minimal-theory)))))

(defthm stories260k-rtl-both-reached-first-step-lookups-retire-correctly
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (or (equal pc 48) (equal pc 76))) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
         (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess)
           :use (s260-each-reached-lookup-prefix-has-clear-range-at-issue
                 stories260k-rtl-both-first-step-lookups-retire-correctly-when-the-range-flag-is-clear)
           :in-theory (theory 'minimal-theory)))
 :rule-classes nil)
