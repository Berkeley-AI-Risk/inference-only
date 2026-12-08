(in-package "SV")

(include-book "source-cached-step-local-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-rms-gain-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-tied-logit-product" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-reached-rotary-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The aligned cursor addresses the exact trained ROM word.

(defthmd s260-an-aligned-explicit-weight-product-issues-its-reference-weight
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model)))
       (value (cadadr (cadr tx))))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-explicit-trained-weight-site-p pc)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (and (signed-byte-p 10 value)
                  (equal (s260-core-pin "arg1" sample) (loghead 64 value)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-aligned-trained-transaction-addresses-the-weight-from-the-live-row-and-column
                   (s model) (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-running-explicit-weight-is-fetched-held-and-sign-extended-at-its-reference-position
                   (s model) (index 1))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise
                            (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-the-trained-weight-is-the-second-reference-argument)
                                      (theory 'minimal-theory)))))

; Combine the weight with the local inputs and their physical widths.

(defthmd s260-a-cached-trained-product-issues-its-reference-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (s260-trained-product-scratch-inputs-p pc tx))
             (s260-product-operands sample (s260-product-code tx)
               (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 0) (fixed (s260-source-configuration)))
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 2) (fixed (s260-source-configuration)))
                 (:instance s260-an-aligned-explicit-weight-product-issues-its-reference-weight
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (model (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (edge (+ origin (len prefix))))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise
                            (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration))
                                        (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-selected-scratch-positions-and-a-trained-word-supply-all-product-operands
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration))
                                                (s260-source-configuration))))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                          (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (sample (mv-nth 1 (s260-instrumented-rise
                             (mv-nth 0 (s260-service-rise
                               (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration))
                                           (list 1 fetch-rx) (s260-source-configuration)))
                               (list 1 wait-rx) (s260-source-configuration)))
                             (list 1 issue-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-trained-product-scratch-inputs-p
                                         s260-the-trained-weight-is-the-second-reference-argument)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-trained-product-has-the-physical-multiplier-domain
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-explicit-trained-weight-site-p pc))
             (and (s260-trained-product-scratch-inputs-p pc tx)
                  (s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance s260-every-reached-projection-satisfies-the-physical-product-operand-domain
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-every-reached-rms-gain-multiply-satisfies-the-physical-product-operand-domain
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                 (:instance s260-the-reached-logit-mac-satisfies-the-product-input-domain
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                          s260-explicit-trained-weight-site-p s260-rms-gain-product-site-p
                          acl2::s260-projection-mac-kind member-equal (:e member-equal) (:e equal)
                          (:e binary-+) commutativity-of-+)
                                      (theory 'minimal-theory)))))

; Discharge each prefix through the common fast multiplier proof.

(defthmd s260-the-released-triple-supplies-the-cached-trained-product-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-trained-product-scratch-inputs-p pc tx)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-trained-product-issues-its-reference-operands
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (edge (+ origin (len prefix)))))
           :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p
                         atom (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-trained-product-slot-supplies-its-third-clock-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-trained-product-scratch-inputs-p pc tx)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-product-inputs
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-the-released-triple-supplies-the-cached-trained-product-operands
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-all-eleven-cached-trained-weight-products-retire-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-explicit-trained-weight-site-p pc)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-trained-product-slot-supplies-its-third-clock-operands
                 (:instance s260-an-aligned-trained-product-has-the-physical-multiplier-domain
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))) (pins slot)))
           :in-theory (union-theories '(s260-trained-product-scratch-inputs-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; The rotary table supplies the selected coefficient from its own ROM.

(defthmd s260-a-cached-rotary-product-issues-its-reference-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (sample (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1))
                  (s260-rotary-scratch-inputs-p pc tx))
             (s260-product-operands sample (s260-product-code tx)
               (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 0) (fixed (s260-source-configuration)))
                 (:instance s260-a-cached-step-issues-the-exact-ordinary-argument
                   (index 1) (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-all-eight-rotary-products-receive-the-reference-coefficient-on-clock-three
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (edge (+ origin (len prefix))))
                 (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (edge (+ origin (len prefix))))
                 (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs
                   (prior (mv-nth 0 (s260-service-rise
                            (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration))
                                        (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration))))
                   (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
                 (:instance s260-rotary-product-operands-from-the-three-observed-buses
                   (buses (s260-port-values (s260-operand-outputs)
                            (mv-nth 1 (s260-service-rise
                              (mv-nth 0 (s260-service-rise
                                (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration))
                                            (list 1 fetch-rx) (s260-source-configuration)))
                                (list 1 wait-rx) (s260-source-configuration)))
                              (list 1 issue-rx) (s260-source-configuration)))))
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration))
                                                (s260-source-configuration))))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                          (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (sample (mv-nth 1 (s260-instrumented-rise
                             (mv-nth 0 (s260-service-rise
                               (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial (s260-source-configuration))
                                           (list 1 fetch-rx) (s260-source-configuration)))
                               (list 1 wait-rx) (s260-source-configuration)))
                             (list 1 issue-rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-rotary-scratch-inputs-p)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-rotary-product-has-the-physical-multiplier-domain
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-rotary-product-site-p pc))
             (and (s260-rotary-scratch-inputs-p pc tx)
                  (s260-product-input-widths-p tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-original-pin-prefix-at-any-aligned-coordinate-uses-the-trained-computation
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed)))
                 (:instance s260-live-rotary-product-inputs-have-the-storage-and-multiplier-widths
                   (q (s260-saved-cursor prior fixed))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                          (:e binary-+) commutativity-of-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-released-triple-supplies-the-cached-rotary-product-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-rotary-scratch-inputs-p pc tx)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-rotary-product-issues-its-reference-operands
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (edge (+ origin (len prefix)))))
           :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p
                         atom (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-rotary-product-slot-supplies-its-third-clock-operands
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-rotary-scratch-inputs-p pc tx)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-product-third-clock-p slot prior fixed tx)))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
           :use ((:instance s260-a-short-prefix-does-not-sample-product-inputs
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-the-released-triple-supplies-the-cached-rotary-product-operands
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot)) (issue-rx (cadr (caddr slot)))
                   (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-all-eight-cached-rotary-products-retire-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-rotary-product-site-p pc)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) 8))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position (len slot) tx
                    (s260-state-after-pins slot prior fixed) fixed rom
                    (s260-reference-after-pins slot edge rom model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-rotary-product-slot-supplies-its-third-clock-operands
                 (:instance s260-an-aligned-rotary-product-has-the-physical-multiplier-domain
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration))) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))) (pins slot)))
           :in-theory (union-theories '(s260-rotary-scratch-inputs-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
