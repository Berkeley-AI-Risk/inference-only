(in-package "SV")

(include-book "source-cached-step-local-arithmetic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-iterative-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-inactive-iterative-unit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The trained transaction determines the operand ranges for any reached slot.

(defthmd s260-a-reached-iterative-transaction-fits-and-uses-a-stored-first-argument
  (b* ((rom (s260-trained-tensors))
       (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (q (s260-saved-cursor prior fixed))
       (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (member-equal (car tx) '(:div :isqrt)))
             (and (s260-slow-request-domain tx)
                  (s260-stored-argument-position-p pc 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-transaction-has-the-current-source-operation
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (rom (s260-trained-tensors)))
                 (:instance s260-all-slow-first-operands-come-from-named-scalars-or-bounded-scratch
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-original-pin-prefix-slow-transaction-uses-safe-operands
                   (edge 1) (pins history) (q (s260-saved-cursor prior fixed))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                         s260-slow-first-operand-layout-p member-equal (:e binary-+) commutativity-of-+)
                                      (theory 'minimal-theory)))))

; Decode the stored first argument at the width of the selected unit.

(defthm s260-a-decoded-operand-supplies-the-iterative-request-word
  (implies (s260-fast-bus-denotes wire pair)
           (and (equal wire (loghead 64 (cadr pair)))
                (implies (unsigned-byte-p 45 (cadr pair))
                         (equal (4vec-concat 45 wire 0) (cadr pair)))))
  :hints (("Goal" :use (s260-decoding-a-reference-word-fixes-its-unsigned-encoding
                        (:instance s260-low-45-bits-of-a-64-bit-encoding (v (cadr pair))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthmd s260-a-cached-iterative-operation-issues-the-exact-first-request-word
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (word (cadar (cadr tx)))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (request (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt))
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (if (equal (car tx) :isqrt)
                 (equal (s260-unit-x :root request) word)
               (equal (s260-unit-x :divider request) (loghead 64 word)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-reached-iterative-transaction-fits-and-uses-a-stored-first-argument
                   (prior (s260-state-after-pins prefix initial fixed)))
                 (:instance s260-a-cached-step-issues-the-exact-immediate-or-stored-argument (index 0))
                 (:instance s260-a-decoded-operand-supplies-the-iterative-request-word
                   (wire (car (s260-port-values (s260-operand-outputs)
                     (mv-nth 1 (s260-service-rise
                       (mv-nth 0 (s260-service-rise
                         (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                     (list 1 fetch-rx) fixed))
                         (list 1 wait-rx) fixed))
                       (list 1 issue-rx) fixed)))))
                   (pair (car (cadr (acl2::m5d-inflight (s260-trained-tensors)
                      (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
                 (:instance s260-slow-request-first-argument-is-the-measured-bus
                   (rx issue-rx)
                   (prior (mv-nth 0 (s260-service-rise
                     (mv-nth 0 (s260-service-rise
                                 (s260-state-after-pins prefix initial fixed) (list 1 fetch-rx) fixed))
                     (list 1 wait-rx) fixed)))))
           :in-theory (union-theories '(s260-slow-request-domain s260-zero-index-is-the-first-list-element
                         member-equal eq (:e equal) (:e member-equal))
                                      (theory 'minimal-theory)))))

; Follow scalar and scratch reads to the variable divisor latch.

(defthmd s260-variable-divisor-layout-agrees-with-the-stored-operand-layout
  (b* ((key (s260-variable-divisor-key pc i))
       (bank (car key))
       (width (s260-variable-divisor-width pc)))
    (implies (s260-variable-divider-site-p pc)
             (and (s260-stored-argument-position-p pc 1)
                  (equal (car (s260-source-operand-template pc 1)) bank)
                  (s260-stored-operand-bank-p bank)
                  (implies (s260-scalar-key-p bank) (equal key (list bank)))
                  (equal (s260-stored-operand-width bank) width)
                  (equal (s260-stored-operand-pin bank snap) (s260-fetched-divisor-word pc snap)))))
  :hints (("Goal" :in-theory (union-theories '(s260-variable-divider-site-p s260-variable-divisor-key
                          s260-variable-divisor-width s260-fetched-divisor-word
                          s260-stored-operand-pin s260-stored-operand-width member-equal
                          (:e s260-stored-argument-position-p) (:e s260-source-operand-template)
                          (:e s260-stored-operand-bank-p) (:e s260-scalar-key-p)
                          car-cons cdr-cons (:e assoc-eq) (:e car) (:e cdr) (:e equal))
                                       (theory 'minimal-theory)))))

(defthmd s260-a-cached-variable-divisor-fetches-its-positive-reference-word
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (pair (cadr (cadr (acl2::m5d-inflight rom model))))
       (value (cadr pair))
       (width (s260-variable-divisor-width pc))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (fetch (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (s260-variable-divider-site-p pc)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp rx) (s260-compute-edge-permitted-p pre))
             (and (posp value) (unsigned-byte-p 64 value) (signed-byte-p width value)
                  (equal (s260-fetched-divisor-word pc fetch) (loghead width value)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (
                 (:instance s260-variable-divisor-pair-is-the-current-model-read
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)))
                 (:instance s260-variable-divisor-layout-agrees-with-the-stored-operand-layout
                   (pc (nth 2 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (i (nth 4 (s260-saved-cursor (s260-state-after-pins prefix initial fixed) fixed)))
                   (snap (mv-nth 2 (s260-instrumented-rise
                           (s260-state-after-pins prefix initial fixed) (list 1 rx) fixed))))
                 (:instance s260-a-matched-cold-safe-prefix-supplies-the-latest-stored-operand
                   (rom (s260-trained-tensors))
                   (pair (cadr (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                       (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))))
                 (:instance s260-all-reached-stored-arguments-fit-their-source-widths
                   (prior (s260-state-after-pins prefix initial fixed))
                   (edge 1) (index 1))
                 (:instance s260-a-reached-iterative-transaction-fits-and-uses-a-stored-first-argument
                   (prior (s260-state-after-pins prefix initial fixed))))
           :in-theory (union-theories '(s260-slow-request-domain s260-the-trained-weight-is-the-second-reference-argument
                          member-equal eq (:e member-equal) (:e equal))
                                       (theory 'minimal-theory)))))

; The divider uses a stored word at five sites and a literal at the others.

(defthmd s260-a-cached-divider-issues-the-exact-second-request-word
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (word (cadadr (cadr tx)))
       ((mv st1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv st2 pre1 &) (s260-service-rise st1 (list 1 wait-rx) fixed))
       (request (mv-nth 1 (s260-instrumented-rise st2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom model))))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (car tx) :div)
                  (equal (acl2::tp-get :age model) 0)
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)))
             (equal (s260-unit-d :divider request) word)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-a-cached-variable-divisor-fetches-its-positive-reference-word (rx fetch-rx))
                 (:instance s260-the-literal-divisor-is-already-on-the-request-when-the-slot-reaches-issue
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-latched-divisor-is-on-the-request-pin-at-issue-age
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (value (cadadr (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                          (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))))
           :in-theory (union-theories '(eq) (theory 'minimal-theory)))))

(defthmd s260-a-live-source-iterative-transaction-is-valid-for-its-unit
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-core-matches-running-model prior fixed model rom)
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt)))
             (s260-valid-slot-transaction-p tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-reached-iterative-transaction-fits-and-uses-a-stored-first-argument
                 (:instance s260-all-reached-stored-arguments-fit-their-source-widths (edge 1) (index 0))
                 (:instance s260-stored-position-selects-a-register
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (index 0))
                 (:instance s260-stored-operand-fits-the-issue-bus-width
                   (bank (car (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) 0))))
                 (:instance s260-signed-word-fits-the-divider-numerator
                   (width (s260-stored-operand-width
                            (car (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) 0))))
                   (v (cadar (cadr (acl2::m5d-inflight (s260-trained-tensors)
                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
                 (:instance s260-valid-iterative-slot-format-from-numerical-ranges
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
           :in-theory (union-theories '(s260-slow-request-domain s260-zero-index-is-the-first-list-element
                         member-equal eq (:e member-equal) (:e equal))
                                      (theory 'minimal-theory)))))

; Only the third clock samples operand data, including in a truncated slot.

(defthmd s260-the-released-triple-supplies-the-cached-iterative-request
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       (slot (list* p0 p1 p2 tail)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt))
                  (equal (acl2::tp-get :age model) 0)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-issue-data-in-slot slot prior fixed tx 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-iterative-operation-issues-the-exact-first-request-word
                 s260-a-cached-divider-issues-the-exact-second-request-word
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins prefix initial fixed))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix))))
                 (:instance s260-last-125-slot-clocks-require-no-additional-operand-assumption
                   (prior (s260-state-after-pins prefix initial fixed))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-sampled-slow-data-forms-the-selected-request
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (q0 (mv-nth 1 (s260-instrumented-rise
                         (mv-nth 0 (s260-service-rise
                           (mv-nth 0 (s260-service-rise (s260-state-after-pins prefix initial fixed)
                                                       (list 1 fetch-rx) fixed))
                           (list 1 wait-rx) fixed))
                         (list 1 issue-rx) fixed)))))
           :in-theory (union-theories '(eq member-equal (:e member-equal)) (theory 'minimal-theory)))))

(defthmd s260-a-cached-iterative-prefix-supplies-its-single-needed-sample
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt))
                  (equal (acl2::tp-get :age model) 0)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-issue-data-in-slot slot prior fixed tx 0)))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((consp (cddr slot)))
           :use ((:instance s260-at-most-two-clocks-do-not-reach-the-iterative-issue-age
                   (prior (s260-state-after-pins prefix initial fixed))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                          (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-first-three-released-pairs-reconstruct-the-slot
                   (prior (s260-state-after-pins prefix initial fixed)))
                 (:instance s260-the-released-triple-supplies-the-cached-iterative-request
                   (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                   (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
           :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-divider-or-square-root-slot-retires-the-reference-word
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (engine (s260-transaction-engine tx))
       (cold (s260-saved-engine engine prior fixed))
       (after (s260-state-after-pins slot prior fixed))
       (next-model (s260-reference-after-pins slot edge rom model))
       (n (len slot)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt))
                  (equal (acl2::tp-get :age model) 0)
                  (s260-typed-idle-unit engine cold)
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= n 128))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-iterative-slot-invariant n tx cold after fixed rom next-model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-iterative-prefix-supplies-its-single-needed-sample
                 (:instance s260-a-live-source-iterative-transaction-is-valid-for-its-unit
                   (prior (s260-state-after-pins prefix initial fixed)))
                 (:instance s260-slot-entry-invariant-from-physical-idle
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-iterative-slot-trace-preserves-the-controller-retirements-and-arithmetic-state
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (cold (s260-saved-engine
                           (s260-transaction-engine
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                           (s260-state-after-pins prefix initial fixed) fixed))
                   (age 0) (pins slot)))
           :in-theory (union-theories '(s260-offset-zero-at-any-slot-length (:e natp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; Preserve the idle unit and recover both entry invariants at retirement.

(defthm stories260k-rtl-a-cached-iterative-slot-restores-both-idle-units-at-retirement
  (b* ((rom (s260-trained-tensors))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (after (s260-state-after-pins slot prior fixed))
       (next-model (s260-reference-after-pins slot edge rom model))
       (n (len slot)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (member-equal (car tx) '(:div :isqrt))
                  (equal (acl2::tp-get :age model) 0)
                  (s260-typed-idle-unit :root (s260-saved-engine :root prior fixed))
                  (s260-typed-idle-unit :divider (s260-saved-engine :divider prior fixed))
                  (acl2::tp-pins-p slot) (s260-released-before-clear-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= n 128))
             (and (s260-compute-segment-p slot prior fixed)
                  (s260-retired-results-agree slot prior fixed edge rom model)
                  (s260-slot-control-position n tx after fixed rom next-model)
                  (if (equal (car tx) :isqrt)
                      (equal (s260-saved-engine :divider after fixed)
                             (s260-saved-engine :divider prior fixed))
                    (equal (s260-saved-engine :root after fixed)
                           (s260-saved-engine :root prior fixed)))
                  (implies (equal n 128)
                           (and (s260-typed-idle-unit :root (s260-saved-engine :root after fixed))
                                (s260-typed-idle-unit :divider (s260-saved-engine :divider after fixed)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-every-cached-divider-or-square-root-slot-retires-the-reference-word
                 (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (age 0) (pins slot) (engine :divider))
                 (:instance s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
                   (prior (s260-state-after-pins prefix initial fixed))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                   (age 0) (pins slot) (engine :root)))
           :in-theory (union-theories '(s260-iterative-slot-invariant s260-slot-control-position
                         s260-transaction-engine s260-engine-operation s260-offset-zero-at-any-slot-length
                         acl2::tp-slot member-equal eq (:e member-equal) (:e equal) (:e natp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
