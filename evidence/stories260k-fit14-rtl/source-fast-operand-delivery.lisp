(in-package "SV")

(include-book "source-short-instruction-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-argument-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-immediate-arguments" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-encodable-immediate-p (pc index)
 (and (s260-immediate-argument-position-p pc index)
      (let ((arg (s260-source-operand-template pc index))) (or (signed-byte-p 64 arg) (eq arg 'acl2::i)))))
(defthmd s260-literal-or-index-fits-the-signed-issue-bus
 (implies (and (unsigned-byte-p 10 i) (or (signed-byte-p 64 arg) (eq arg 'acl2::i)))
    (signed-byte-p 64 (acl2::tp-index arg (s260-reference-index-env i j k ell pos))))
 :hints (("Goal" :use (s260-immediate-value-from-the-loop-coordinate)
     :in-theory (e/d (unsigned-byte-p signed-byte-p integer-range-p natp) (acl2::tp-index s260-reference-index-env)))))
(defthmd s260-a-signed-64-bit-integer-round-trips-through-the-bus
 (implies (signed-byte-p 64 v) (and (unsigned-byte-p 64 (loghead 64 v)) (equal (logext 64 (loghead 64 v)) v))))
(defthmd s260-current-immediate-pair-fits-signed-64
 (b* ((pc (nth 2 (s260-saved-cursor prior fixed))) (tx (acl2::m5d-inflight rom s)) (pair (nth index (cadr tx))))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (s260-encodable-immediate-p pc index))
     (signed-byte-p 64 (cadr pair))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-live-counter-fields-for-immediate-arguments (rx 0))
    (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
    (:instance s260-reference-transaction-keeps-its-literal-or-index-operand (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))) (env (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed)) (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed)) (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed)))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
    (:instance s260-literal-or-index-fits-the-signed-issue-bus (arg (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) index))
      (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))))
   :in-theory (union-theories '(s260-encodable-immediate-p s260-immediate-argument-position-p s260-source-operand-template
     s260-site-transaction-for-cursor s260-model-transaction-at-source-site s260-core-matches-running-model atom eq eql (:e bitp) (:e consp) car-cons cdr-cons)
                       (theory 'minimal-theory)))))
(defthmd s260-current-literal-or-index-denotes-the-signed-reference-integer
 (b* ((pc (nth 2 (s260-saved-cursor prior fixed))) (tx (acl2::m5d-inflight rom s)) (pair (nth index (cadr tx)))
     (sample (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (bus (nth index (s260-port-values (s260-operand-outputs) sample))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-encodable-immediate-p pc index))
     (s260-fast-bus-denotes bus pair)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-current-immediate-pair-fits-signed-64
     stories260k-rtl-each-literal-and-loop-index-argument-is-the-encoded-reference-operand-on-its-own-bus
    (:instance s260-a-signed-64-bit-integer-round-trips-through-the-bus (v (cadr (nth index (cadr (acl2::m5d-inflight rom s)))))))
    :in-theory (union-theories '(s260-fast-bus-denotes s260-encodable-immediate-p) (theory 'minimal-theory)))))

(defund s260-exact-argument-position-p (pc index pair)
 (or (s260-encodable-immediate-p pc index)
   (and (s260-stored-argument-position-p pc index)
        (let ((bank (car (s260-source-operand-template pc index)))) (or (s260-scalar-key-p bank) (signed-byte-p (s260-stored-operand-width bank) (cadr pair)))))))
(defthmd s260-stored-word-encoding-is-numeric
 (unsigned-byte-p 64 (loghead 64 (logext width v))))
(defthmd s260-current-immediate-is-on-the-issue-bus-after-two-intake-clocks
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx)) ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (sample (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s)))
      (pc (nth 2 (s260-saved-cursor prior fixed))) (pair (nth index (cadr (acl2::m5d-inflight rom s)))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
        (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0) (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1))
        (s260-encodable-immediate-p pc index))
     (s260-fast-bus-denotes (nth index (s260-port-values (s260-operand-outputs) sample)) pair)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
    s260-fetch-and-issue-share-the-instruction-and-index
    (:instance s260-running-pre-pins-identify-their-program-point (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))) (rx issue-rx))
    (:instance s260-current-literal-or-index-denotes-the-signed-reference-integer (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))) (rx issue-rx) (s (mv-nth 0 (acl2::tp-cycle (list 1 wait-rx) (1+ edge) rom (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))))
  :in-theory (theory 'minimal-theory))))
(defthm s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

    (pc (nth 2 (s260-saved-cursor ending fixed)))
    (edge (+ (len segment) (1+ owner))) (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
    ((mv s1 pre0 &) (s260-service-rise ending p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
    (issue (mv-nth 1 (s260-service-rise s2 p2 fixed))) (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom model)))
    (pair (nth index (cadr (acl2::m5d-inflight rom model))))
    (wire (nth index (s260-port-values (s260-operand-outputs) issue))))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (s260-retired-results-agree segment launched fixed (1+ owner) rom running) (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (equal (acl2::tp-get :age model) 0)
    (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-exact-argument-position-p pc index pair)) (s260-fast-bus-denotes wire pair)))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
    (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    (:instance s260-current-immediate-is-on-the-issue-bus-after-two-intake-clocks (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history))))))
    s260-reached-stored-argument-has-a-defining-write-and-its-fetched-bits
    (:instance s260-stored-word-encoding-is-numeric (width (s260-stored-operand-width (car (s260-source-operand-template (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) index))))
      (v (cadr (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))))
    stories260k-rtl-every-scalar-and-scratch-argument-reaches-the-issue-bus-with-its-reference-storage-bits-after-correct-retirements)
   :in-theory (union-theories '(s260-exact-argument-position-p s260-fast-bus-denotes) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-fast-register-arity (op)
 (case op ((:copy :sat :abs) 1) ((:add :sub :max) 2) (:sign-select 3) (:winner 4) (otherwise 0)))
(defund s260-ordinary-fast-input-domain (pc tx)
 (let ((n (s260-fast-register-arity (car tx))) (args (cadr tx)))
   (and (< 0 n) (s260-exact-argument-position-p pc 0 (nth 0 args))
     (or (< n 2) (s260-exact-argument-position-p pc 1 (nth 1 args)))
     (or (< n 3) (s260-exact-argument-position-p pc 2 (nth 2 args)))
     (or (< n 4) (s260-exact-argument-position-p pc 3 (nth 3 args))))))
(defund s260-unconditionally-encodable-source (pc index)
 (or (s260-encodable-immediate-p pc index)
     (and (s260-stored-argument-position-p pc index) (s260-scalar-key-p (car (s260-source-operand-template pc index))))))
(defund s260-scalar-and-immediate-fast-site-p (pc)
 (let ((n (s260-fast-register-arity (car (s260-address-instruction pc)))))
    (and (< 0 n) (s260-unconditionally-encodable-source pc 0)
       (or (< n 2) (s260-unconditionally-encodable-source pc 1)) (or (< n 3) (s260-unconditionally-encodable-source pc 2))
       (or (< n 4) (s260-unconditionally-encodable-source pc 3)))))
(defun s260-scalar-and-immediate-fast-sites (n)
 (if (zp n) nil
    (if (s260-scalar-and-immediate-fast-site-p (1- n)) (cons (1- n) (s260-scalar-and-immediate-fast-sites (1- n)))
        (s260-scalar-and-immediate-fast-sites (1- n)))))
(value-triple (s260-scalar-and-immediate-fast-sites 104))

(defthmd s260-an-encodable-scalar-or-constant-needs-no-range-assumption
 (implies (s260-unconditionally-encodable-source pc index) (s260-exact-argument-position-p pc index pair))
 :hints (("Goal" :in-theory (enable s260-unconditionally-encodable-source s260-exact-argument-position-p))))
(defthmd s260-scalar-fast-sites-satisfy-the-argument-domain
 (implies (and (equal (car tx) (car (s260-address-instruction pc))) (s260-scalar-and-immediate-fast-site-p pc))
    (s260-ordinary-fast-input-domain pc tx))
 :hints (("Goal" :in-theory (union-theories '(s260-scalar-and-immediate-fast-site-p s260-ordinary-fast-input-domain
            s260-an-encodable-scalar-or-constant-needs-no-range-assumption) (theory 'minimal-theory)))))
(defthmd s260-positive-fast-register-arity-means-an-ordinary-alu-operation
 (implies (s260-ordinary-fast-input-domain pc tx) (and (s260-fast-op-p (car tx)) (not (eq (car tx) :lut))))
 :hints (("Goal" :in-theory (e/d (s260-ordinary-fast-input-domain s260-fast-register-arity s260-fast-op-p member-equal)
        (s260-exact-argument-position-p)))))
(defthmd s260-four-selected-positions-supply-the-ordinary-fast-operands
 (implies (and (s260-ordinary-fast-input-domain pc tx) (implies (s260-exact-argument-position-p pc 0 (nth 0 (cadr tx))) (s260-fast-bus-denotes (nth 0 words) (nth 0 (cadr tx))))
        (implies (s260-exact-argument-position-p pc 1 (nth 1 (cadr tx))) (s260-fast-bus-denotes (nth 1 words) (nth 1 (cadr tx))))
        (implies (s260-exact-argument-position-p pc 2 (nth 2 (cadr tx))) (s260-fast-bus-denotes (nth 2 words) (nth 2 (cadr tx))))
        (implies (s260-exact-argument-position-p pc 3 (nth 3 (cadr tx))) (s260-fast-bus-denotes (nth 3 words) (nth 3 (cadr tx)))))
   (s260-fast-source-operands-match tx (nth 0 words) (nth 1 words) (nth 2 words) (nth 3 words) weight exp))
 :hints (("Goal" :do-not-induct t :in-theory (e/d (s260-ordinary-fast-input-domain s260-fast-source-operands-match
    s260-fast-register-arity member-equal) (s260-fast-bus-denotes s260-exact-argument-position-p nth)) )) )
(defthmd s260-observed-issue-buses-are-the-four-source-alu-inputs
 (b* ((sample (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (words (s260-port-values (s260-operand-outputs) pre)))
  (and (equal (nth 0 words) (s260-core-pin "arg0" sample))
       (equal (nth 1 words) (s260-core-pin "arg1" sample))
       (equal (nth 2 words) (s260-core-pin "arg2" sample))
       (equal (nth 3 words) (s260-core-pin "arg3" sample))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-original-groups-on-both-edges (paths (s260-operand-outputs))))
   :in-theory (e/d (s260-operand-outputs s260-port-values s260-core-pin s260-pin)
              (svex-env-lookup s260-service-rise s260-instrumented-rise s260-machine)))))
(defthmd s260-aligned-transaction-has-the-current-source-operation
 (b* ((pc (nth 2 (s260-saved-cursor prior fixed))))
  (implies (s260-core-matches-running-model prior fixed s rom) (equal (car (acl2::m5d-inflight rom s)) (car (s260-address-instruction pc)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0)))
    :in-theory (union-theories '(s260-site-transaction-for-cursor s260-model-transaction-names-its-instruction-op (:e bitp)) (theory 'minimal-theory)))))

(defthm s260-every-fast-operand-from-an-immediate-scalar-or-in-range-scratch-word-is-correct-on-the-single-issue-clock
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
    (not (s260-reference-cancel-p model)) (not (s260-reference-cancel-p m1)) (s260-ordinary-fast-input-domain pc tx))
      (s260-fast-source-operands-match tx (s260-core-pin "arg0" sample) (s260-core-pin "arg1" sample) (s260-core-pin "arg2" sample) (s260-core-pin "arg3" sample) (s260-core-pin "weight_q" sample) (s260-core-pin "exp_value" sample))))
 :hints (("Goal" :do-not '(preprocess) :use
  ((:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 0))
    (:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 1))
    (:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 2))
    (:instance s260-any-reached-immediate-scalar-or-in-range-scratch-value-is-the-signed-integer-on-its-selected-issue-bus (index 3))
    (:instance s260-observed-issue-buses-are-the-four-source-alu-inputs (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration)))) (pins (list 1 issue-rx)) (fixed (s260-source-configuration)))
    (:instance s260-four-selected-positions-supply-the-ordinary-fast-operands (pc (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))) (words (s260-port-values (s260-operand-outputs) (mv-nth 1 (s260-service-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
       (weight (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration))))) (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))))
  :in-theory (theory 'minimal-theory))) :rule-classes nil)
