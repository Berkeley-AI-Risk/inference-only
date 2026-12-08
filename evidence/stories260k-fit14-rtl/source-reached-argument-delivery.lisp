(in-package "SV")

(include-book "source-inactive-iterative-unit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-retired-slow-requests" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-no-instruction-stores-or-issues-at-age-zero-or-one
 (implies (member-equal age '(0 1))
      (and (not (equal age 2)) (not (equal age (s260-encoded-store-age op)))))
 :hints (("Goal" :in-theory (enable s260-encoded-store-age member-equal))))
(defthmd s260-two-low-strobes-permit-the-released-edge
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0)
                (equal (s260-core-pin "issue" sample) 0) (equal (s260-core-pin "store" sample) 0))
           (s260-compute-edge-permitted-p pre)))
 :hints (("Goal" :use ((:instance s260-handshake-and-result-are-original-observations (pins (list 1 rx)))
        (:instance s260-selected-unit-suffices-for-program-progress (pins (list 1 rx))))
    :in-theory (union-theories '(s260-required-unit-ready-p eq eql (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-every-uncancelled-fetch-and-wait-clock-is-fault-free
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (age (acl2::tp-get :age s)))
  (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0) (s260-core-matches-running-model prior fixed s rom)
                (member-equal age '(0 1)))
           (s260-compute-edge-permitted-p pre)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-two-low-strobes-permit-the-released-edge
    s260-aligned-transaction-has-a-four-bit-operation s260-on-each-uncancelled-running-clock-the-iterative-unit-controls-come-from-the-real-instruction
    (:instance s260-no-instruction-stores-or-issues-at-age-zero-or-one (age (acl2::tp-get :age s)) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*)))
    (:instance s260-issue-and-store-are-timed-independently-of-the-unit-responses
              (pins (list 1 rx)) (age (acl2::tp-get :age s)) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*))))
   :in-theory (theory 'minimal-theory))))
(defthmd s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) ((mv s1 pre0 &) (s260-service-rise prior p0 fixed))
      (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s))) (pre1 (mv-nth 1 (s260-service-rise s1 p1 fixed))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
                (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0) (not (s260-reference-cancel-p s)))
    (and (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
         (s260-core-matches-running-model s1 fixed m1 rom) (equal (acl2::tp-get :age m1) 1))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-every-uncancelled-fetch-and-wait-clock-is-fault-free (rx fetch-rx))
    (:instance s260-synchronized-intake-clock (rx fetch-rx))
    (:instance s260-every-uncancelled-fetch-and-wait-clock-is-fault-free (rx wait-rx)
          (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
  :in-theory (union-theories '((:e member-equal) (:e natp) (:e <) (:e binary-+)) (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-scalar-and-scratch-argument-reaches-the-issue-bus-with-its-reference-storage-bits-after-correct-retirements
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

    (pc (nth 2 (s260-saved-cursor ending fixed)))
    (edge (+ (len segment) (1+ owner))) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
    ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
    (issue (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model)))
    (pair (nth index (cadr (acl2::m5d-inflight rom model)))) (addr (car pair)) (bank (car addr)) (v (cadr pair))
    (width (s260-stored-operand-width bank)) (status (s260-most-recent-operand-store addr segment launched fixed (1+ owner) rom running))
    (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (s260-retired-results-agree segment launched fixed (1+ owner) rom running) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (acl2::tp-get :age model) 0)
    (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-stored-argument-position-p pc index))
    (and (equal status :matched) (equal (s260-core-pin "age" issue) 2)
         (equal wire (loghead 64 (logext width v))) (equal (logext 64 wire) (logext width v))
         (implies (or (s260-scalar-key-p bank) (signed-byte-p width v)) (equal (logext 64 wire) v)))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
    (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    s260-reached-stored-argument-has-a-defining-write-and-its-fetched-bits
    (:instance s260-stored-position-selects-a-register (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
    (:instance s260-the-last-store-to-a-read-register-matches-after-a-correct-retirement-prefix (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))) (addr (car (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))))
    stories260k-rtl-every-stored-scalar-or-scratch-argument-reaches-its-own-issue-bus-when-its-latest-write-matches)
   :in-theory (union-theories '(eq eql) (theory 'minimal-theory)))) :rule-classes nil)
