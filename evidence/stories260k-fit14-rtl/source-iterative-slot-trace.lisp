(in-package "SV")

(include-book "source-iterative-clock-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-receiving-does-not-change-the-arithmetic-transaction
 (equal (acl2::m5d-inflight rom (s260-receiving-reference s rx)) (acl2::m5d-inflight rom s))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-inflight s260-receiving-keeps-engine-field eq (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-reference-engine-continues-the-same-iterative-transaction-at-each-interior-age
 (b* ((age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)) ((mv next & commit) (acl2::tp-engine rom s)))
  (implies (and (natp age) (< age 127) (member-eq (car tx) '(:isqrt :div))
                (or (zp age) (equal (acl2::tp-get :txn s) tx)))
     (and (not commit) (equal (acl2::tp-get :age next) (1+ age))
          (equal (acl2::tp-get :plan next) (acl2::tp-get :plan s))
          (equal (acl2::tp-get :index next) (acl2::tp-get :index s))
          (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s))
          (equal (acl2::tp-get :tape next) (acl2::tp-get :tape s)))))
 :hints (("Goal" :cases ((zp (acl2::tp-get :age s)) (eq (car (acl2::m5d-inflight rom s)) :isqrt))
    :in-theory (union-theories '(acl2::tp-engine acl2::m5d-inflight acl2::tp-slot s260-reference-get-after-set
         natp nfix member-equal endp atom (:e car) (:e cdr) (:e consp)
         mv-nth (:e binary-+) (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-original-cycle-preserves-the-iterative-transaction-and-increases-its-age
 (b* ((age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)) ((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s))
           (natp age) (< age 127) (member-eq (car tx) '(:isqrt :div)))
   (and (not commit) (equal (acl2::tp-get :age next) (1+ age)) (equal (acl2::m5d-inflight rom next) tx))))
 :hints (("Goal" :do-not '(preprocess)
   :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
     (:instance s260-reference-engine-continues-the-same-iterative-transaction-at-each-interior-age (s (s260-receiving-reference s rx))))
   :in-theory (union-theories '(acl2::m5d-engine-valid acl2::m5d-inflight s260-receiving-keeps-engine-field natp nfix eq (:e equal))
                              (theory 'minimal-theory)))))
(defthmd s260-iterative-result-of-the-original-transaction
 (b* ((tx (acl2::tp-transaction decoded ram rom tape)))
  (implies (member-eq (car tx) '(:div :isqrt))
           (equal (nth 3 tx) (acl2::tp-value (car tx) (cadr tx)))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-transaction s260-run-nth-cons (:e binary-+) (:e zp) (:e car) (:e cdr)
               (:e consp) (:e equal) member-equal endp atom eq eql car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-numerical-slot-decoding-at-word-width
 (b* ((engine (s260-transaction-engine tx)) (x (s260-transaction-request-value tx)) (d (s260-transaction-request-denominator tx)))
  (implies (and (member-eq (car tx) '(:div :isqrt))
      (implies (eq (car tx) :div) (signed-byte-p 64 (cadar (cadr tx)))))
      (equal (s260-iterative-reference-result engine x d) (acl2::tp-value (car tx) (cadr tx)))))
 :hints (("Goal" :cases ((eq (car tx) :div)) :in-theory (e/d (s260-transaction-engine s260-transaction-request-value
    s260-transaction-request-denominator s260-iterative-reference-result acl2::tp-value member-equal)
    (round acl2::tp-root-iter logext loghead integer-length signed-byte-p)))))

(defund s260-valid-slot-transaction-p (tx)
 (b* ((engine (s260-transaction-engine tx)) (x (s260-transaction-request-value tx)) (d (s260-transaction-request-denominator tx)))
  (and (member-eq (car tx) '(:div :isqrt)) (s260-legal-iterative-request engine x d)
       (equal (s260-iterative-reference-result engine x d) (nth 3 tx)))))
(defund s260-unit-follows-transaction (prior fixed tx age cold)
 (b* ((engine (s260-transaction-engine tx)) (x (s260-transaction-request-value tx)) (d (s260-transaction-request-denominator tx)))
  (and (s260-typed-idle-unit engine cold)
       (equal (s260-saved-engine engine prior fixed) (s260-slot-registers-at-age engine age x d cold)))))
(defund s260-issue-data-on-this-clock (sample tx age)
 (b* ((engine (s260-transaction-engine tx)) (x (s260-transaction-request-value tx)) (d (s260-transaction-request-denominator tx)))
  (implies (equal age 2) (and (equal (s260-unit-x engine sample) x) (equal (s260-unit-d engine sample) d)))))
(defthmd s260-iterative-transaction-retires-at-age-127
 (implies (member-eq (car tx) '(:div :isqrt))
      (equal (1- (acl2::tp-slot (car tx))) 127))
 :hints (("Goal" :in-theory (enable acl2::tp-slot member-equal))))
(defthmd s260-iterative-source-step-at-the-original-model-coordinate
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-service-rise prior p fixed)) (sample (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
  (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0) (s260-core-matches-running-model prior fixed s rom)
                (s260-valid-slot-transaction-p tx) (s260-unit-follows-transaction prior fixed tx age cold)
                (s260-issue-data-on-this-clock sample tx age))
   (and (unsigned-byte-p 7 age) (s260-compute-edge-permitted-p pre) (s260-completed-result-agrees pre tx age)
        (s260-unit-follows-transaction next fixed tx (1+ age) cold)
        (implies (equal age 2) (equal (s260-engine-pin (s260-transaction-engine tx) "request_ready_o" sample) 1))
        (implies (equal age 127) (s260-typed-idle-unit (s260-transaction-engine tx) (s260-saved-engine (s260-transaction-engine tx) next fixed))))))
 :hints (("Goal" :do-not '(preprocess)
  :use (s260-running-iterative-instruction-supplies-the-slot-control-and-data
     (:instance s260-iterative-transaction-retires-at-age-127 (tx (acl2::m5d-inflight rom s)))
     (:instance stories260k-rtl-a-scheduled-iterative-clock-is-fault-free-and-writes-the-reference-answer-on-the-last-edge
       (age (acl2::tp-get :age s)) (engine (s260-transaction-engine (acl2::m5d-inflight rom s)))
       (x (s260-transaction-request-value (acl2::m5d-inflight rom s))) (d (s260-transaction-request-denominator (acl2::m5d-inflight rom s)))))
  :in-theory (union-theories '(s260-valid-slot-transaction-p s260-unit-follows-transaction s260-issue-data-on-this-clock
          s260-completed-result-agrees s260-same-service-state (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-interior-of-a-live-iterative-slot-keeps-the-model-aligned
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-service-rise prior p fixed)) ((mv model & &) (acl2::tp-cycle p edge rom s))
      (age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-valid-slot-transaction-p tx)
                 (natp age) (< age 127) (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)))
   (and (equal (s260-core-pin "done" pre) 0) (equal (acl2::tp-get :age model) (1+ age)) (equal (acl2::m5d-inflight rom model) tx)
        (s260-core-matches-running-model next fixed model rom))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
     s260-original-cycle-preserves-the-iterative-transaction-and-increases-its-age)
   :in-theory (union-theories '(s260-core-matches-running-model s260-valid-slot-transaction-p member-equal
            endp atom (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)))))

(defun s260-issue-data-in-slot (pins prior fixed tx age)
 (if (atom pins) t
   (b* (((mv next pre &) (s260-instrumented-rise prior (car pins) fixed)))
     (and (s260-issue-data-on-this-clock pre tx age)
          (s260-issue-data-in-slot (cdr pins) next fixed tx (1+ age))))))
(defthmd s260-remaining-slot-data-after-issue-is-unrestricted
 (implies (and (natp age) (< 2 age)) (s260-issue-data-in-slot pins prior fixed tx age))
 :hints (("Goal" :induct (s260-issue-data-in-slot pins prior fixed tx age)
          :in-theory (enable s260-issue-data-in-slot s260-issue-data-on-this-clock))))
(defthm s260-model-and-physical-unit-advance-on-each-legal-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (sample (mv-nth 1 (s260-instrumented-rise prior p fixed)))
      ((mv model & &) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (equal (s260-pin "clear" pre) 0)
                (not (s260-reference-cancel-p s)) (natp age) (< age 128)
                (equal (acl2::tp-get :age s) age) (equal (acl2::m5d-inflight rom s) tx) (s260-valid-slot-transaction-p tx)
                (s260-core-matches-running-model prior fixed s rom) (s260-unit-follows-transaction prior fixed tx age cold)
                (s260-issue-data-on-this-clock sample tx age))
   (and (s260-compute-edge-permitted-p pre) (s260-completed-result-agrees pre tx age)
        (s260-unit-follows-transaction next fixed tx (1+ age) cold)
        (implies (< age 127)
          (and (equal (s260-core-pin "done" pre) 0) (equal (acl2::tp-get :age model) (1+ age))
               (equal (acl2::m5d-inflight rom model) tx) (s260-core-matches-running-model next fixed model rom)))
        (implies (equal age 127) (s260-typed-idle-unit (s260-transaction-engine tx) (s260-saved-engine (s260-transaction-engine tx) next fixed))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-pin-is-a-pair
           (:instance s260-iterative-source-step-at-the-original-model-coordinate (rx (cadr p)))
           (:instance s260-interior-of-a-live-iterative-slot-keeps-the-model-aligned (rx (cadr p))))
     :in-theory (union-theories '((:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)
(defun s260-iterative-slot-induction (pins prior fixed edge rom s age)
 (if (atom pins) (list prior edge s age)
     (b* ((p (car pins)) ((mv next & &) (s260-service-rise prior p fixed)) ((mv model & &) (acl2::tp-cycle p edge rom s)))
       (s260-iterative-slot-induction (cdr pins) next fixed (1+ (nfix edge)) rom model (1+ age)))))
(defthm s260-nonempty-slot-has-an-interior-clock-or-ends-now
 (implies (and (natp age) (natp n) (<= (+ age (1+ n)) 128))
    (and (< age 128) (natp (1+ age)) (<= (+ (1+ age) n) 128) (equal (+ age (1+ n)) (+ (1+ age) n))
         (implies (posp n) (< age 127)) (implies (not (< age 127)) (and (equal age 127) (equal n 0))))) :rule-classes nil)

(defund s260-iterative-slot-invariant (age tx cold prior fixed rom s)
 (and (s260-unit-follows-transaction prior fixed tx age cold)
      (if (equal age 128)
          (s260-typed-idle-unit (s260-transaction-engine tx) (s260-saved-engine (s260-transaction-engine tx) prior fixed))
          (and (s260-core-matches-running-model prior fixed s rom)
               (equal (acl2::tp-get :age s) age) (equal (acl2::m5d-inflight rom s) tx)))))
(defthmd s260-iterative-slot-invariant-preserved-on-a-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (sample (mv-nth 1 (s260-instrumented-rise prior p fixed)))
      ((mv model & &) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (equal (s260-pin "clear" pre) 0)
                (not (s260-reference-cancel-p s)) (natp age) (< age 128) (s260-valid-slot-transaction-p tx)
                (s260-iterative-slot-invariant age tx cold prior fixed rom s) (s260-issue-data-on-this-clock sample tx age))
     (and (s260-iterative-slot-invariant (1+ age) tx cold next fixed rom model)
          (implies (< age 127) (equal (s260-core-pin "done" pre) 0)) (s260-compute-edge-permitted-p pre)
          (s260-completed-result-agrees pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s)))))
 :hints (("Goal" :use (s260-model-and-physical-unit-advance-on-each-legal-pin-pair) :do-not '(preprocess)
   :in-theory (e/d (s260-iterative-slot-invariant) (acl2::m5d-inflight acl2::tp-get s260-service-rise
     s260-instrumented-rise acl2::tp-cycle s260-core-matches-running-model len s260-typed-idle-unit s260-unit-follows-transaction
     s260-compute-edge-permitted-p s260-completed-result-agrees s260-reference-cancel-p s260-pin s260-core-pin)))))
(defthmd s260-nonempty-pin-count-positive (implies (consp a) (posp (len a))) :hints (("Goal" :expand ((len a)))))
(defthmd s260-age-plus-zero-is-the-age (implies (natp a) (equal (+ a 0) a)))
(defthm s260-iterative-slot-trace-preserves-the-controller-retirements-and-arithmetic-state
 (b* ((n (len pins)) (end (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)))
  (implies (and (natp age) (<= (+ age n) 128) (s260-valid-slot-transaction-p tx)
      (s260-iterative-slot-invariant age tx cold prior fixed rom s)
      (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed)
      (s260-model-without-cancel pins edge rom s) (s260-issue-data-in-slot pins prior fixed tx age))
    (and (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s)
         (s260-iterative-slot-invariant (+ age n) tx cold end fixed rom model))))
 :hints (("Goal" :induct (s260-iterative-slot-induction pins prior fixed edge rom s age)
   :in-theory (union-theories '(s260-iterative-slot-induction endp atom) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use ((:instance s260-nonempty-pin-count-positive (a (cdr pins))) (:instance s260-iterative-slot-invariant-preserved-on-a-pin-pair (p (car pins)))
     (:instance s260-nonempty-slot-has-an-interior-clock-or-ends-now (n (len (cdr pins)))))
   :expand ((len pins) (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (:free (a) (s260-issue-data-in-slot pins prior fixed tx a))
      (s260-model-without-cancel pins edge rom s) (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s)
      (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s))
   :in-theory (union-theories '(endp atom s260-same-service-state natp posp (:type-prescription len) (:e binary-+) (:e natp) (:e equal) (:e <) (:e bitp)
       s260-nonempty-pin-count-positive) (theory 'minimal-theory)))
 ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
         (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s))
   :in-theory (union-theories '(endp atom s260-age-plus-zero-is-the-age) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-signed-word-fits-the-divider-numerator
 (implies (and (posp width) (<= width 64) (signed-byte-p width v)) (signed-byte-p 64 v))
 :hints (("Goal" :in-theory (disable signed-byte-p))))
(defthmd s260-model-inflight-iterative-result-is-the-operation-on-its-arguments
 (b* ((tx (acl2::m5d-inflight rom s)))
  (implies (member-eq (car tx) '(:div :isqrt)) (equal (nth 3 tx) (acl2::tp-value (car tx) (cadr tx)))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-inflight s260-iterative-result-of-the-original-transaction) (theory 'minimal-theory)))))
(defthmd s260-valid-iterative-slot-format-from-numerical-ranges
 (b* ((tx (acl2::m5d-inflight rom s)) (num (cadar (cadr tx))) (den (cadadr (cadr tx))))
  (implies (and (member-eq (car tx) '(:div :isqrt)) (signed-byte-p 64 num)
                (if (eq (car tx) :isqrt) (unsigned-byte-p 45 num) (and (unsigned-byte-p 64 den) (posp den))))
           (s260-valid-slot-transaction-p tx)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-model-inflight-iterative-result-is-the-operation-on-its-arguments
     (:instance s260-numerical-slot-decoding-at-word-width (tx (acl2::m5d-inflight rom s))))
   :in-theory (e/d (s260-valid-slot-transaction-p s260-legal-iterative-request s260-transaction-engine s260-transaction-request-value
            s260-transaction-request-denominator member-equal)
         (acl2::m5d-inflight acl2::tp-value s260-iterative-reference-result unsigned-byte-p signed-byte-p loghead posp)))))
(defthm s260-every-slow-transaction-reached-on-the-trained-first-run-is-valid-for-the-unit
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (model (s260-reference-after-pins segment (1+ owner) rom running))
 (tx (acl2::m5d-inflight rom model)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (member-eq (car tx) '(:div :isqrt)))
          (s260-valid-slot-transaction-p tx)))
 :hints (("Goal" :do-not '(preprocess) :use
     (s260-every-first-operand-of-a-reached-root-or-division-fits-the-source-capture-register
      (:instance s260-reached-stored-argument-has-a-known-width-and-every-scalar-fits (index 0))
      (:instance s260-signed-word-fits-the-divider-numerator (width (s260-stored-operand-width (car (s260-source-operand-template (nth 2 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) 0)))) (v (cadar (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))))
      stories260k-rtl-every-running-square-root-argument-fits-45-bits-and-every-reference-divisor-is-positive-and-fits-64-bits
      (:instance s260-valid-iterative-slot-format-from-numerical-ranges (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      :in-theory (union-theories '(member-equal endp atom eq eql (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))))
 :rule-classes nil)
