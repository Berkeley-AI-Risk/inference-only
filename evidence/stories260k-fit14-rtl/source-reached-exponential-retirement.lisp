(in-package "SV")

(include-book "source-reached-exponential-response" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-fast-instructions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The issue edge consumes the reference lookup response. Proving the
; sticky range flag clear on reached traces is the remaining lookup premise.

(defund s260-exponential-range-clear-at-issue-p (pins prior fixed)
  (if (atom (cddr pins)) t
    (b* (((mv s1 & &) (s260-service-rise prior (car pins) fixed))
         ((mv s2 & &) (s260-service-rise s1 (cadr pins) fixed))
         ((mv & issue &) (s260-service-rise s2 (caddr pins) fixed)))
      (equal (s260-core-pin "exp_range" issue) 0))))

(defthmd s260-lookup-status-is-the-same-in-the-two-issue-samples
  (equal (s260-port-values '(("core" . "exp_valid") ("core" . "exp_fault"))
                          (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
         (s260-port-values '(("core" . "exp_valid") ("core" . "exp_fault"))
                          (mv-nth 1 (s260-service-rise prior pins fixed))))
  :hints (("Goal" :use ((:instance s260-original-groups-on-both-edges
               (paths '(("core" . "exp_valid") ("core" . "exp_fault")))))
            :in-theory (union-theories '((:e s260-projected-paths-known-p) (:e s260-machine) (:e cdr) (:e car))
                                        (theory 'minimal-theory)))))

(defthmd s260-correct-exponential-data-and-range-status-supply-the-fast-issue-sample
  (b* ((p1 (list 1 fetch-rx)) (p2 (list 1 wait-rx)) (p3 (list 1 issue-rx))
       ((mv s1 & &) (s260-service-rise prior p1 fixed))
       ((mv s2 & &) (s260-service-rise s1 p2 fixed))
       (pre (mv-nth 1 (s260-instrumented-rise s2 p3 fixed)))
       (slot (list* p1 p2 p3 tail)))
    (implies (and (eq (car tx) :lut) (equal (s260-core-pin "exp_valid" pre) 1)
                  (equal (s260-core-pin "exp_fault" pre) 0)
                  (unsigned-byte-p 31 (s260-core-pin "exp_value" pre))
                  (equal (s260-core-pin "exp_value" pre) (cadar (last (cadr tx))))
                  (s260-exponential-range-clear-at-issue-p slot prior fixed))
             (s260-fast-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-lookup-status-is-the-same-in-the-two-issue-samples
                  (prior (mv-nth 0 (s260-service-rise
                            (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))
                            (list 1 wait-rx) fixed)))
                  (pins (list 1 issue-rx))))
           :in-theory (union-theories
             '(s260-exponential-range-clear-at-issue-p s260-fast-third-clock-p s260-short-issue-status-p
               s260-fast-source-operands-match s260-port-values s260-core-pin s260-pin
               atom eq (:e equal) (:e consp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd s260-reached-lookup-supplies-the-issue-sample-when-range-is-clear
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (or (equal pc 48) (equal pc 76)) (s260-exponential-range-clear-at-issue-p slot ending fixed))
            (s260-fast-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess)
  :use ((:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    stories260k-rtl-both-first-step-lookup-sites-supply-the-trained-response-at-issue
    (:instance s260-correct-exponential-data-and-range-status-supply-the-fast-issue-sample
      (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
   :in-theory (theory 'minimal-theory))))

(defthmd s260-each-prefix-of-a-reached-lookup-supplies-the-sample-when-range-is-clear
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (or (equal pc 48) (equal pc 76)) (s260-exponential-range-clear-at-issue-p slot ending fixed)) (s260-fast-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-reached-lookup-supplies-the-issue-sample-when-range-is-clear (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))))

(defthm stories260k-rtl-both-first-step-lookups-retire-correctly-when-the-range-flag-is-clear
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (or (equal pc 48) (equal pc 76)) (s260-exponential-range-clear-at-issue-p slot ending fixed)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
         (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-each-prefix-of-a-reached-lookup-supplies-the-sample-when-range-is-clear
   (:instance s260-the-reached-lookup-result-is-the-trained-rom-word-at-its-clamped-scalar
                    (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)))
   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
     (pins slot) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history)))))))
   :in-theory (union-theories '(s260-fast-op-p member-eq) (theory 'minimal-theory)))) :rule-classes nil)
