(in-package "SV")

(include-book "source-trained-weight-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-progress-domain-at-an-aligned-source-clock
 (implies (s260-core-matches-running-model prior fixed s rom)
    (s14-progress-domain (s260-saved-cursor prior fixed)))
 :hints (("Goal" :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory)))))
(defthmd s260-the-weight-operand-bus-on-clock-three-uses-the-age-zero-instruction
 (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (issue (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s)))
      (pc (nth 2 (s260-saved-cursor prior fixed))) (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-core-matches-running-model prior fixed s rom)
      (equal (acl2::tp-get :age s) 0) (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
      (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1)) (s260-weight-argument-position-p pc index))
    (equal wire (s260-signed-bus 10 (s260-core-pin "weight_q" issue)))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance s260-fetch-and-issue-share-the-instruction-and-index (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
   (:instance s260-an-explicit-weight-argument-is-sign-extended-onto-its-own-bus (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (rx issue-rx) (fixed (s260-source-configuration)))
   (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior (s260-source-configuration))))
   (:instance s260-progress-domain-at-an-aligned-source-clock (fixed (s260-source-configuration)) (rom (s260-trained-tensors))))
 :in-theory (union-theories '(s260-weight-argument-position-p s260-source-operand-template eq) (theory 'minimal-theory)))))
(defthmd s260-the-weight-register-on-clock-three-holds-the-reference-encoding
 (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (issue (mv-nth 1 (s260-service-rise s2 p2 fixed)))
      (pc (nth 2 (s260-saved-cursor prior fixed))) (tx (acl2::m5d-inflight rom s)) (key (car (nth index (cadr tx)))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-core-matches-running-model prior fixed s rom)
        (equal (acl2::tp-get :age s) 0) (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
        (not (s260-reference-cancel-p s))
        (not (member-equal (car tx) '(:embed :lut))) (s260-weight-argument-position-p pc index) (s260-weight-key-p key))
    (and (signed-byte-p 10 (acl2::tp-read key (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))
      (equal (s260-core-pin "weight_q" issue) (loghead 10 (acl2::tp-read key (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))))))
 :hints (("Goal" :do-not '(preprocess) :use (
   s260-a-reached-weight-read-selects-the-model-flat-address-and-holds-after-fetch
   (:instance s260-trained-weight-at-fetch-is-still-on-the-read-register-on-the-issue-clock (addr (s14-flat-address (car (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
   (:instance s260-a-weight-key-has-the-checked-released-coefficient (key (car (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) s))))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
   (:instance s260-the-weight-register-is-the-same-in-both-samples (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
 :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))

(defthmd s260-the-physical-ten-bit-word-is-lifted-to-the-signed-argument
 (implies (signed-byte-p 10 (cadr pair))
  (let* ((v (cadr pair)) (word (s260-signed-bus 10 (loghead 10 v))))
    (and (equal word (loghead 64 v)) (s260-fast-bus-denotes word pair))))
 :hints (("Goal" :use ((:instance s260-read-register-bits-encode-the-signed-argument (width 10) (value (cadr pair))))
   :in-theory (e/d (s260-fast-bus-denotes signed-byte-p integer-range-p) (s260-signed-bus)))))
(defthm s260-a-running-explicit-weight-is-fetched-held-and-sign-extended-at-its-reference-position
 (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (issue (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s)))
      (pc (nth 2 (s260-saved-cursor prior fixed))) (tx (acl2::m5d-inflight rom s))
      (pair (nth index (cadr tx))) (key (car pair)) (v (cadr pair))
      (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-core-matches-running-model prior fixed s rom)
        (equal (acl2::tp-get :age s) 0) (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
        (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1))
        (not (member-equal (car tx) '(:embed :lut))) (s260-weight-argument-position-p pc index) (s260-weight-key-p key))
     (and (signed-byte-p 10 v) (equal wire (loghead 64 v)) (s260-fast-bus-denotes wire pair))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance s260-selected-weight-address-comes-from-resolving-its-source-position (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
   (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
   s260-the-weight-operand-bus-on-clock-three-uses-the-age-zero-instruction
   s260-the-weight-register-on-clock-three-holds-the-reference-encoding
   (:instance s260-the-physical-ten-bit-word-is-lifted-to-the-signed-argument (pair (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) s))))))
 :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-explicit-trained-weight-site-p (pc)
  (member-equal pc '(6 11 15 19 54 63 68 72 85 94 99)))
(defthmd s260-the-live-weights-resolve-to-a-real-word-of-the-right-table
 (implies (and (s260-explicit-trained-weight-site-p pc) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
    (s260-weight-key-p (acl2::tp-address (s260-source-operand-template pc 1) (s260-reference-index-env i j k ell pos))))
 :hints (("Goal" :cases ((equal pc 6) (equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54) (equal pc 63) (equal pc 68) (equal pc 72) (equal pc 85) (equal pc 94) (equal pc 99))
    :in-theory (e/d (s260-explicit-trained-weight-site-p s260-weight-key-p s260-source-operand-template s260-reference-index-env
              acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get
              acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p acl2::m5d-pc-dim acl2::m5d-source-block
              acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region acl2::m5d-layout acl2::tp-layer acl2::tp-rms
              acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-head acl2::tp-block)
                    (acl2::m5d-pc-slot s260-address-instruction)) :do-not-induct t)))

(defthmd s260-the-explicit-trained-sites-select-argument-one-of-a-product
 (implies (s260-explicit-trained-weight-site-p pc)
   (and (s260-weight-argument-position-p pc 1) (s260-product-transaction-p (list (car (s260-address-instruction pc))))
       (not (member-equal (car (s260-address-instruction pc)) '(:embed :lut)))))
 :hints (("Goal" :cases ((equal pc 6) (equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54) (equal pc 63) (equal pc 68) (equal pc 72) (equal pc 85) (equal pc 94) (equal pc 99))
    :in-theory (union-theories '(s260-explicit-trained-weight-site-p member-equal (:e equal) (:e s260-weight-argument-position-p)
       (:e s260-address-instruction) (:e s260-product-transaction-p) (:e car) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-the-aligned-trained-transaction-addresses-the-weight-from-the-live-row-and-column
 (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q)) (tx (acl2::m5d-inflight rom s)))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (s260-explicit-trained-weight-site-p pc))
    (and (s260-weight-argument-position-p pc 1) (s260-product-transaction-p tx) (not (member-equal (car tx) '(:embed :lut)))
         (s260-weight-key-p (car (nth 1 (cadr tx)))))))
 :hints (("Goal" :do-not '(preprocess) :use
  ((:instance s260-the-explicit-trained-sites-select-argument-one-of-a-product (pc (nth 2 (s260-saved-cursor prior fixed))))
   (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
   (:instance s260-the-live-weights-resolve-to-a-real-word-of-the-right-table
      (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed))))
   s260-aligned-transaction-has-the-current-source-operation
   (:instance s260-selected-weight-address-comes-from-resolving-its-source-position (index 1)))
 :in-theory (union-theories '(s260-product-transaction-p s260-core-matches-running-model
                              (:e car) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-the-trained-weight-is-the-second-reference-argument
 (equal (nth 1 xs) (cadr xs))
 :hints (("Goal" :in-theory (enable nth))))
(defthm stories260k-rtl-every-reached-explicit-weight-product-receives-its-trained-operand-on-clock-three
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed)))
      (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model))) (snap (mv-nth 1 (s260-instrumented-rise s2 p2 fixed)))
      (v (cadadr (cadr tx))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
      (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
      (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
      (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-explicit-trained-weight-site-p pc))
    (and (signed-byte-p 10 v) (equal (s260-core-pin "arg1" snap) (loghead 64 v)))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance s260-the-aligned-trained-transaction-addresses-the-weight-from-the-live-row-and-column (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (rom (s260-trained-tensors)))
   (:instance s260-a-running-explicit-weight-is-fetched-held-and-sign-extended-at-its-reference-position (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))) (index 1))
   (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (pins (list 1 issue-rx)) (fixed (s260-source-configuration))))
  :in-theory (union-theories '(s260-the-trained-weight-is-the-second-reference-argument) (theory 'minimal-theory)))) :rule-classes nil)
