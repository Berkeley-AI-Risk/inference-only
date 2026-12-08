(in-package "SV")

(include-book "source-cached-step-exponential" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-inactive-iterative-unit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Inside a slot, only a lookup at age one needs a known clamp input.

(defun s260-slot-exponential-inputs-known-p (age tx pins prior fixed)
  (declare (xargs :measure (len pins)
                  :hints (("Goal" :in-theory (disable s260-core-pin s260-instrumented-rise
                                                      unsigned-byte-p)))))
  (if (atom pins) t
    (b* ((p (car pins))
         ((mv next sample &) (s260-instrumented-rise prior p fixed)))
      (and (implies (and (equal age 1) (equal (car tx) :lut))
                    (unsigned-byte-p 64 (s260-core-pin "arg0" sample)))
           (s260-slot-exponential-inputs-known-p (1+ (nfix age)) tx (cdr pins) next fixed)))))

(defthmd s260-an-exponential-safe-slot-edge-keeps-the-unit-and-cursor-matched
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-service-rise prior p fixed))
       (sample (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (model (mv-nth 0 (acl2::tp-cycle p edge rom s)))
       (before (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed)))
       (after (mv-nth 1 (s260-instrumented-rise next '(1 1) fixed))))
    (implies (and (acl2::tp-pins-p (list p)) (equal (car p) 1)
                  (natp age) (< age (acl2::tp-slot (car tx)))
                  (s260-slot-control-position age tx prior fixed rom s)
                  (s260-compute-edge-permitted-p pre)
                  (not (s260-reference-cancel-p s))
                  (s260-exp-safe-sample-p before)
                  (implies (and (equal age 1) (equal (car tx) :lut))
                           (unsigned-byte-p 64 (s260-core-pin "arg0" sample))))
             (and (s260-slot-control-position (1+ age) tx next fixed rom model)
                  (s260-exp-safe-sample-p after))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair
                 s260-exponential-safety-across-one-permitted-binary-pin
                 (:instance s260-slot-control-position-on-the-next-clock
                   (rx (cadr p)) (fixed (s260-source-configuration))))
           :expand ((acl2::tp-pins-p (list p)))
           :in-theory (union-theories '(s260-slot-control-position s260-same-service-state
                                        endp atom (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-exponential-safe-slot-within-range-keeps-its-unit-safe
  (b* ((fixed (s260-source-configuration))
       (after (s260-state-after-pins pins prior fixed))
       (before (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed))))
    (implies (and (natp age) (<= (+ age (len pins)) (acl2::tp-slot (car tx)))
                  (s260-slot-control-position age tx prior fixed rom s)
                  (acl2::tp-pins-p pins)
                  (s260-compute-segment-p pins prior fixed)
                  (s260-model-without-cancel pins edge rom s)
                  (s260-slot-exponential-inputs-known-p age tx pins prior fixed)
                  (s260-exp-safe-sample-p before))
             (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed)))))
  :hints (("Goal" :induct (s260-iterative-slot-induction pins prior (s260-source-configuration) edge rom s age)
           :in-theory (union-theories '(s260-iterative-slot-induction endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-an-exponential-safe-slot-edge-keeps-the-unit-and-cursor-matched (p (car pins)))
                 (:instance s260-splitting-one-clock-from-a-bounded-instruction-prefix
                   (n (len (cdr pins))) (size (acl2::tp-slot (car tx)))))
           :expand ((len pins) (acl2::tp-pins-p pins) (acl2::tp-pins-p (list (car pins)))
                    (s260-model-without-cancel pins edge rom s)
                    (s260-compute-segment-p pins prior (s260-source-configuration))
                    (s260-state-after-pins pins prior (s260-source-configuration))
                    (:free (a) (s260-slot-exponential-inputs-known-p a tx pins prior (s260-source-configuration))))
           :in-theory (union-theories '(endp atom s260-same-service-state nfix natp
                                        (:type-prescription len) (:e natp) (:e equal) (:e bitp) (:e acl2::tp-pins-p)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s260-state-after-pins pins prior (s260-source-configuration)))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; The clocks after that sample need no additional operand premise.

(defthmd s260-a-slot-after-the-exponential-request-needs-no-extra-data
  (implies (or (not (equal (car tx) :lut)) (< 1 (nfix age)))
           (s260-slot-exponential-inputs-known-p age tx pins prior fixed))
  :hints (("Goal" :induct (s260-slot-exponential-inputs-known-p age tx pins prior fixed)
           :in-theory (union-theories '(s260-slot-exponential-inputs-known-p atom natp nfix)
                                      (theory 'minimal-theory)))))

(defthmd s260-one-observed-argument-supplies-the-exponential-inputs-for-the-slot
  (b* ((p0 (car pins))
       (p1 (cadr pins))
       (s1 (mv-nth 0 (s260-service-rise prior p0 fixed)))
       (wait (mv-nth 1 (s260-instrumented-rise s1 p1 fixed))))
    (implies (implies (and (consp pins) (consp (cdr pins)) (equal (car tx) :lut))
                      (unsigned-byte-p 64 (s260-core-pin "arg0" wait)))
             (s260-slot-exponential-inputs-known-p 0 tx pins prior fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :cases ((consp pins) (consp (cdr pins)))
           :expand ((s260-slot-exponential-inputs-known-p 0 tx pins prior fixed)
                    (:free (state0) (s260-slot-exponential-inputs-known-p 1 tx (cdr pins) state0 fixed)))
           :in-theory (union-theories '(s260-a-slot-after-the-exponential-request-needs-no-extra-data
                                        s260-same-service-state atom (:e equal) (:e <)
                                        (:e binary-+) (:e nfix))
                                      (theory 'minimal-theory)))))

; The cached lookup proof discharges the one input premise.

(defthmd s260-a-cached-slot-supplies-its-only-needed-exponential-input
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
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
                  (equal (acl2::tp-get :age model) 0)
                  (acl2::tp-pins-p slot)
                  (s260-compute-segment-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model))
             (s260-slot-exponential-inputs-known-p 0 tx slot prior fixed)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-one-observed-argument-supplies-the-exponential-inputs-for-the-slot
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (pins slot)
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s))))
                 (:instance s260-a-cached-lookup-clamps-the-reference-scalar-on-clock-two
                   (fixed (s260-source-configuration)) (fetch-rx (cadar slot)) (wait-rx (cadadr slot)))
                 (:instance s260-aligned-transaction-has-the-current-source-operation
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))
                 (:instance s260-only-two-source-instructions-are-exponential-lookups
                   (pc (nth 2 (s260-saved-cursor
                                (s260-state-after-pins prefix initial (s260-source-configuration))
                                (s260-source-configuration)))))
                 (:instance s260-running-register-limits-for-bank-strobes
                   (q (s260-saved-cursor (s260-state-after-pins prefix initial (s260-source-configuration))
                                         (s260-source-configuration))))
                 (:instance s260-binary-pin-is-a-pair (p (car slot)))
                 (:instance s260-binary-pin-is-a-pair (p (cadr slot))))
           :expand ((acl2::tp-pins-p slot) (acl2::tp-pins-p (cdr slot))
                    (:free (prior) (s260-compute-segment-p slot prior (s260-source-configuration)))
                    (:free (prior) (s260-compute-segment-p (cdr slot) prior (s260-source-configuration)))
                    (:free (edge rom model) (s260-model-without-cancel slot edge rom model)))
           :in-theory (union-theories '(s260-core-matches-running-model s260-same-service-state
                                        atom endp (:e bitp) (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-each-cached-instruction-prefix-preserves-exponential-safety
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (prior (s260-state-after-pins prefix initial fixed))
       (model (s260-reference-after-pins prefix origin rom s))
       (edge (+ origin (len prefix)))
       (tx (acl2::m5d-inflight rom model))
       (after (s260-state-after-pins slot prior fixed)))
    (implies (and (s260-matching-running-prefix-p prefix initial fixed origin rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model prior fixed model rom)
                  (s260-cold-service-cursor s nil)
                  (equal model (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
                  (s260-last-position-agrees-with-tape prior fixed model)
                  (equal (acl2::tp-get :age model) 0)
                  (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed)))
                  (acl2::tp-pins-p slot)
                  (s260-compute-segment-p slot prior fixed)
                  (s260-model-without-cancel slot edge rom model)
                  (<= (len slot) (acl2::tp-slot (car tx))))
             (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise after '(1 1) fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-slot-supplies-its-only-needed-exponential-input
                 (:instance s260-an-exponential-safe-slot-within-range-keeps-its-unit-safe
                   (age 0) (pins slot)
                   (prior (s260-state-after-pins prefix initial (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (edge (+ origin (len prefix)))
                   (s (s260-reference-after-pins prefix origin (s260-trained-tensors) s))
                   (tx (acl2::m5d-inflight (s260-trained-tensors)
                         (s260-reference-after-pins prefix origin (s260-trained-tensors) s)))))
           :in-theory (union-theories '(s260-slot-control-position s260-offset-zero-at-any-slot-length (:e natp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
