(in-package "SV")

(include-book "source-reached-trained-weight-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-model-projection-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-slow-operand-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-trained-product-scratch-inputs-p (pc tx)
 (let ((args (cadr tx)))
  (and (s260-explicit-trained-weight-site-p pc) (s260-product-transaction-p tx)
     (s260-exact-argument-position-p pc 0 (nth 0 args))
     (or (eq (car tx) :mul) (s260-exact-argument-position-p pc 2 (nth 2 args))))))
(defthmd s260-selected-scratch-positions-and-a-trained-word-supply-all-product-operands
 (implies (and (s260-trained-product-scratch-inputs-p pc tx)
     (equal (s260-core-pin "arg1" sample) (loghead 64 (cadr (nth 1 (cadr tx)))))
     (implies (s260-exact-argument-position-p pc 0 (nth 0 (cadr tx))) (s260-fast-bus-denotes (s260-core-pin "arg0" sample) (nth 0 (cadr tx))))
     (implies (s260-exact-argument-position-p pc 2 (nth 2 (cadr tx))) (s260-fast-bus-denotes (s260-core-pin "arg2" sample) (nth 2 (cadr tx)))))
    (s260-product-operands sample (s260-product-code tx)
       (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx)))
 :hints (("Goal" :cases ((eq (car tx) :mul)) :do-not '(preprocess)
    :in-theory (union-theories '(s260-trained-product-scratch-inputs-p s260-product-operands s260-product-argument s260-product-code
       s260-decoding-a-reference-word-fixes-its-unsigned-encoding eq (:e s14-op-code) (:e equal)) (theory 'minimal-theory)))))
(defthm s260-a-product-with-a-trained-weight-and-in-range-scratch-inputs-receives-its-reference-words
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
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-trained-product-scratch-inputs-p pc tx))
      (s260-product-operands sample (s260-product-code tx) (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
 :hints (("Goal" :do-not '(preprocess) :use
  ((:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 0))
    (:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 2))
    (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
    stories260k-rtl-every-reached-explicit-weight-product-receives-its-trained-operand-on-clock-three
    (:instance s260-selected-scratch-positions-and-a-trained-word-supply-all-product-operands (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))) (sample (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))))
   :in-theory (union-theories '(s260-trained-product-scratch-inputs-p s260-the-trained-weight-is-the-second-reference-argument) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-reached-trained-product-instruction-supplies-its-single-sample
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (s260-trained-product-scratch-inputs-p pc tx))
            (s260-product-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    s260-a-product-with-a-trained-weight-and-in-range-scratch-inputs-receives-its-reference-words
)
   :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p atom eq (:e equal) (:e consp) car-cons cdr-cons)
                              (theory 'minimal-theory)))))
(defthmd s260-each-prefix-of-a-reached-trained-product-instruction-has-correct-issue-inputs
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (s260-trained-product-scratch-inputs-p pc tx)) (s260-product-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use ((:instance s260-a-short-prefix-does-not-sample-product-inputs (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-reached-trained-product-instruction-supplies-its-single-sample (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))))

(defthm s260-a-reached-trained-product-retires-correctly-when-its-other-operands-fit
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
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (s260-product-input-widths-p tx) (s260-trained-product-scratch-inputs-p pc tx)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-each-prefix-of-a-reached-trained-product-instruction-has-correct-issue-inputs

   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
     (pins slot) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history)))))))
   :in-theory (union-theories '(s260-trained-product-scratch-inputs-p) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-projection-mac-selects-the-partial-dot-trained-weight-and-activation
 (b* ((w (acl2::s260-projection-mac-kind pc)) (s (acl2::s14-stage-projection w))
      (acc (list (nth 5 s) i)) (key (list :rom w ell i j)) (act (list (nth 4 s) j))
      (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and w (natp i) (natp j) (natp ell))
   (and (equal (car tx) :mac) (equal (s260-transaction-trained-product tx) 1)
        (equal (cadr tx)
               (list (list acc (acl2::tp-read acc ram rom tape)) (list key (acl2::tp-read key ram rom tape))
                     (list act (acl2::tp-read act ram rom tape)))))))
 :hints (("Goal" :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54) (equal pc 68) (equal pc 72) (equal pc 85))
    :in-theory (e/d (acl2::s260-projection-mac-kind acl2::s14-stage-projection s260-model-transaction-at-source-site
      s260-transaction-trained-product s14-b s260-reference-index-env acl2::tp-transaction acl2::tp-args
      acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
       (acl2::tp-read acl2::tp-value s260-address-instruction))
    :do-not-induct t)))
(defthmd s260-projection-source-widths-imply-the-actual-scratch-words-and-lane-widths
 (and (implies (signed-byte-p 16 x) (and (signed-byte-p 40 x) (signed-byte-p 56 x) (signed-byte-p 64 x) (integerp x)))
      (implies (signed-byte-p 10 x) (signed-byte-p 64 x))
      (implies (signed-byte-p 40 x) (signed-byte-p 64 x)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))
(defthmd s260-a-projection-mac-needs-the-signed40-a16-and-trained10-operands
 (b* ((w (acl2::s260-projection-mac-kind pc)) (s (acl2::s14-stage-projection w))
      (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and w (natp i) (natp j) (natp ell)
       (signed-byte-p 40 (acl2::tp-read (list (nth 5 s) i) ram rom tape))
       (signed-byte-p 16 (acl2::tp-read (list (nth 4 s) j) ram rom tape))
       (signed-byte-p 10 (acl2::tp-read (list :rom w ell i j) ram rom tape)))
    (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54) (equal pc 68) (equal pc 72) (equal pc 85)) :do-not '(preprocess)
    :use (s260-projection-mac-selects-the-partial-dot-trained-weight-and-activation)
    :in-theory (union-theories '(acl2::s260-projection-mac-kind s260-trained-product-scratch-inputs-p
       s260-product-input-widths-p s260-exact-argument-position-p s260-product-code s260-product-argument s260-product-legal
       s260-product-transaction-p s260-projection-source-widths-imply-the-actual-scratch-words-and-lane-widths
       (:e s260-explicit-trained-weight-site-p) (:e acl2::s14-stage-projection) (:e s260-encodable-immediate-p) (:e s260-stored-argument-position-p)
       (:e s260-source-operand-template) (:e s260-stored-operand-width) (:e s260-scalar-key-p) (:e s14-op-code)
       (:e bitp) member-equal eq eql nth (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s260-every-live-projection-satisfies-the-physical-product-operand-domain
 (b* ((w (acl2::s260-projection-mac-kind pc)) (ram (s260-trained-prefix-ram pc i j k ell pos tape))
      (rom (acl2::stories260k-fixed-rom))
      (tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
  (implies (and w (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance acl2::s260-each-projection-mac-follows-the-projection-clear-and-linearizes-the-reached-row
        (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
    (:instance acl2::s260-the-live-projection-reads-its-actual-signed40-and-a16-words
        (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape tape))
    (:instance acl2::s14-seven-stage-projections-have-all-reference-parameters (acl2::w (acl2::s260-projection-mac-kind pc)))
    (:instance acl2::s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths (acl2::w (acl2::s260-projection-mac-kind pc))
        (acl2::r i) (acl2::j j) (acl2::ell ell) (acl2::ram (s260-trained-prefix-ram pc i j k ell pos tape)) (acl2::tape tape))
    (:instance s260-a-projection-mac-needs-the-signed40-a16-and-trained10-operands
        (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(s260-trained-prefix-ram) (theory 'minimal-theory)))))
(defthmd s260-every-reached-projection-satisfies-the-physical-product-operand-domain
 (b* ((pc (nth 2 q)) (tx (s260-trained-coordinate-transaction q tape)))
  (implies (and (s14-progress-domain q) (acl2::s260-projection-mac-kind pc))
    (and (s260-trained-product-scratch-inputs-p pc tx) (s260-product-input-widths-p tx))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-source-legal-registers-identify-live-coordinates
    (:instance s260-every-live-projection-satisfies-the-physical-product-operand-domain
      (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
   :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-tensors-are-the-original-trained-rom)
                                 (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-seven-reached-layer-projection-macs-retire-the-trained-reference-result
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
          (acl2::s260-projection-mac-kind pc) (<= (len slot) 8))
    (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
        (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model)))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-a-reached-trained-product-retires-correctly-when-its-other-operands-fit
        stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
        (:instance s260-every-reached-projection-satisfies-the-physical-product-operand-domain
           (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (tape (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
