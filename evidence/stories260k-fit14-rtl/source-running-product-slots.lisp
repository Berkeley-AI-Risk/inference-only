(in-package "SV")

(include-book "source-running-product-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-product-issue-data-p (age tx sample)
 (implies (equal age 2) (s260-product-operands sample (s260-product-code tx)
      (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
(defund s260-product-slot-position (age tx prior fixed rom s)
 (and (s260-slot-control-position age tx prior fixed rom s)
      (s260-product-stage age (s260-product-regs prior fixed) (s260-product-code tx) (s260-transaction-trained-product tx) (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))))
(defun s260-product-inputs-through-slot (pins prior fixed tx age)
 (if (atom pins) t
  (b* (((mv next pre &) (s260-instrumented-rise prior (car pins) fixed)))
   (and (s260-product-issue-data-p age tx pre) (s260-product-inputs-through-slot (cdr pins) next fixed tx (1+ age))))))
(defthmd s260-age-inside-an-eight-clock-slot-fits-three-bits
  (implies (and (natp age) (< age 8)) (unsigned-byte-p 3 age))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))
(defthmd s260-product-clock-uses-the-measured-registers-and-retires-the-original-transaction
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (snap (mv-nth 1 (s260-instrumented-rise prior p fixed)))
      (model (mv-nth 0 (acl2::tp-cycle p edge rom s))))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (equal (s260-pin "clear" pre) 0)
      (not (s260-reference-cancel-p s)) (natp age) (< age 8) (s260-product-transaction-p tx) (s260-product-input-widths-p tx)
      (s260-product-slot-position age tx prior fixed rom s) (s260-product-issue-data-p age tx snap))
     (and (s260-compute-edge-permitted-p pre) (s260-product-slot-position (1+ age) tx next fixed rom model)
        (s260-completed-result-agrees pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s))
        (implies (not (equal age 7)) (equal (s260-core-pin "done" pre) 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-pin-is-a-pair
     s260-age-inside-an-eight-clock-slot-fits-three-bits s260-product-transaction-has-the-short-numerical-opcode
     (:instance s260-the-multiplier-gets-its-real-opcode-age-issue-and-lane-every-running-clock (rx (cadr p)))
     (:instance s260-product-measured-edge-advances (op (s260-product-code tx)) (trained (s260-transaction-trained-product tx)) (a (s260-product-argument 0 tx)) (b (s260-product-argument 1 tx)) (c (s260-product-argument 2 tx)))
     (:instance s260-handshake-and-result-are-original-observations (pins p))
     (:instance s260-fast-result-of-a-running-transaction-is-defined-by-its-operands)
     s260-multiplier-arguments-compute-the-transaction-result
     (:instance s260-ordinary-short-slot-clock-requires-no-unit-data))
   :in-theory (union-theories '(s260-product-slot-position s260-slot-control-position s260-product-input-widths-p s260-product-attempt-p
        s260-product-issue-data-p s260-completed-result-agrees s260-same-service-state car-cons cdr-cons
        (:e equal) (:e bitp) (:e binary-+) eq) (theory 'minimal-theory)))))

(defthm s260-each-product-instruction-prefix-progresses-and-retires-the-reference-result
 (b* ((n (len pins)) (end (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)))
  (implies (and (s260-product-transaction-p tx) (s260-product-input-widths-p tx) (natp age) (<= (+ age n) 8) (s260-product-slot-position age tx prior fixed rom s)
     (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
     (s260-product-inputs-through-slot pins prior fixed tx age))
   (and (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s)
        (s260-product-slot-position (+ age n) tx end fixed rom model))))
 :hints (("Goal" :induct (s260-iterative-slot-induction pins prior fixed edge rom s age)
   :in-theory (union-theories '(s260-iterative-slot-induction endp atom) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use ((:instance s260-product-clock-uses-the-measured-registers-and-retires-the-original-transaction (p (car pins)))
            (:instance s260-nonempty-pin-count-positive (a (cdr pins)))
            (:instance s260-short-interior-age-when-there-is-another-clock (n (len (cdr pins))))
            (:instance s260-splitting-one-clock-from-a-bounded-instruction-prefix (n (len (cdr pins))) (size 8)))
   :expand ((len pins) (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (:free (a) (s260-product-inputs-through-slot pins prior fixed tx a))
      (s260-model-without-cancel pins edge rom s) (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s)
      (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s))
   :in-theory (union-theories '(endp atom s260-same-service-state natp (:type-prescription len) (:e equal) (:e bitp) car-cons cdr-cons)
                             (theory 'minimal-theory)))
 ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
         (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s))
   :in-theory (union-theories '(endp atom s260-age-plus-zero-is-the-age) (theory 'minimal-theory)))) :rule-classes nil)
(defthmd s260-product-clocks-after-issue-require-no-new-input-values
 (implies (and (natp age) (< 2 age)) (s260-product-inputs-through-slot pins prior fixed tx age))
 :hints (("Goal" :induct (s260-product-inputs-through-slot pins prior fixed tx age)
    :in-theory (e/d (s260-product-inputs-through-slot s260-product-issue-data-p)
       (s260-service-rise s260-instrumented-rise s260-product-operands)))))
(defund s260-product-third-clock-p (pins prior fixed tx)
 (if (atom (cddr pins)) t
   (b* (((mv s1 & &) (s260-service-rise prior (car pins) fixed))
        ((mv s2 & &) (s260-service-rise s1 (cadr pins) fixed))
        ((mv & sample &) (s260-instrumented-rise s2 (caddr pins) fixed)))
     (s260-product-issue-data-p 2 tx sample))))
(defthmd s260-only-the-third-clock-samples-the-products-selected-operands
 (implies (s260-product-third-clock-p pins prior fixed tx) (s260-product-inputs-through-slot pins prior fixed tx 0))
 :hints (("Goal" :cases ((consp pins) (consp (cdr pins)) (consp (cddr pins))) :do-not '(preprocess)
   :expand ((s260-product-inputs-through-slot pins prior fixed tx 0)
        (:free (p) (s260-product-inputs-through-slot (cdr pins) p fixed tx 1))
        (:free (p) (s260-product-inputs-through-slot (cddr pins) p fixed tx 2)))
   :in-theory (union-theories '(s260-product-third-clock-p s260-product-issue-data-p s260-product-clocks-after-issue-require-no-new-input-values
         s260-same-service-state atom (:e natp) (:e <) (:e binary-+) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-a-reached-product-needs-only-its-selected-multiplicands-and-accumulator-on-clock-three
 (b* ((n (len pins)) (end (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)) (tx (acl2::m5d-inflight rom s)))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
      (s260-product-transaction-p tx) (s260-product-input-widths-p tx)
      (acl2::tp-pins-p pins) (s260-released-before-clear-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
      (<= n 8) (s260-product-third-clock-p pins prior fixed tx))
    (and (s260-compute-segment-p pins prior fixed) (s260-retired-results-agree pins prior fixed edge rom s)
         (s260-slot-control-position n tx end fixed rom model))))
 :hints (("Goal" :do-not '(preprocess) :use
   ((:instance s260-each-product-instruction-prefix-progresses-and-retires-the-reference-result (age 0) (tx (acl2::m5d-inflight rom s)))
    (:instance s260-only-the-third-clock-samples-the-products-selected-operands (tx (acl2::m5d-inflight rom s)))
    (:instance s260-product-transaction-has-the-short-numerical-opcode (tx (acl2::m5d-inflight rom s))))
   :in-theory (union-theories '(s260-product-slot-position s260-product-stage-before-issue-and-after-store s260-slot-control-position
       s260-offset-zero-at-any-slot-length (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)
