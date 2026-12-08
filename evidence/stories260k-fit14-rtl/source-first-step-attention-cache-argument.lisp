(in-package "SV")

(include-book "source-first-step-cache-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-attention-cache-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-argument-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s260-reference-cache-reads-use-only-the-working-memory
  (implies (or (equal (car addr) :kc) (equal (car addr) :vc))
           (equal (acl2::tp-read addr ram rom tape)
                  (acl2::tp-read addr ram nil nil)))
  :hints (("Goal" :in-theory (enable acl2::tp-read))))

(defthmd s260-a-reached-attention-product-reads-an-in-range-key-in-its-cache-bank
  (b* ((tx (acl2::m5d-inflight rom s))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (pair (nth 2 (cadr tx)))
       (addr (car pair)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (or (equal pc 43) (equal pc 51)))
             (and (equal (car addr) (if (equal pc 43) :kc :vc))
                  (s260-cache-address-p addr)
                  (equal (s260-first-ordinary-read (car addr) (s260-direct-read-addresses tx)) addr)
                  (equal (cadr pair) (acl2::tp-read addr (acl2::tp-get :ram s) nil nil))
                  (equal addr (s260-attention-cache-key pc
                                (nth 4 (s260-saved-cursor prior fixed))
                                (nth 5 (s260-saved-cursor prior fixed))
                                (nth 6 (s260-saved-cursor prior fixed))
                                (nth 7 (s260-saved-cursor prior fixed)))))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal (nth 2 (s260-saved-cursor prior fixed)) 43))
           :use (s260-live-source-attention-products-select-the-resolved-cache-key
                 (:instance s260-live-reference-cache-keys-are-in-range
                   (addr (car (nth 2 (cadr (acl2::m5d-inflight rom s))))))
                 (:instance s260-first-selected-read-is-a-member
                   (bank (car (car (nth 2 (cadr (acl2::m5d-inflight rom s))))))
                   (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
                 (:instance s260-reference-cache-reads-use-only-the-working-memory
                   (addr (car (nth 2 (cadr (acl2::m5d-inflight rom s)))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories
                       '(s260-attention-cache-key car-cons cdr-cons cons-equal
                         (:e equal) (:e member-equal) (:e consp))
                       (theory 'minimal-theory)))))

; At a reached first-STEP attention product the operand arrives from the
; exact earlier store, provided the prefix retired as the reference did.
(defthm stories260k-rtl-first-step-attention-products-take-the-reference-cache-word-at-issue
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (edge (+ (len segment) (1+ owner)))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (tx (acl2::m5d-inflight rom model))
       (value (cadr (nth 2 (cadr tx))))
       ((mv s1 pre0 &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model)))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
                  (or (equal pc 43) (equal pc 51))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (and (equal (s260-core-pin "age" issue) 2)
                  (equal (nth 2 (s260-port-values (s260-operand-outputs) issue)) (loghead 64 value)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix
                   (rom (s260-trained-tensors)))
                 (:instance stories260k-rtl-every-first-step-attention-read-has-an-earlier-store-to-its-cache-key
                   (rom (s260-trained-tensors)))
                 stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
                 (:instance s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                   (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
                 (:instance s260-a-reached-attention-product-reads-an-in-range-key-in-its-cache-bank
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))
                    (fixed (s260-source-configuration))
                    (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                    (rom (s260-trained-tensors)) (rx fetch-rx))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))
                    (fixed (s260-source-configuration))
                    (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                    (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-fetch-and-issue-share-the-instruction-and-index
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))
                    (fixed (s260-source-configuration))
                    (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                    (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance stories260k-rtl-the-attention-cache-argument-is-the-signed-reference-word-after-a-correct-store
                   (initial (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (initial-model (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))) (pins segment) (edge (1+ (1+ (len history))))
                   (rom (s260-trained-tensors)) (addr (car (nth 2 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))))))
           :in-theory (union-theories '(eq eql member-equal (:e member-equal) (:e equal) car-cons cdr-cons)
                                     (theory 'minimal-theory))))
  :rule-classes nil)
