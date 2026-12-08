(in-package "SV")

(include-book "source-reached-iterative-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-typed-idle-unit-retains-its-registers-when-another-opcode-runs
 (implies (and (member-eq engine '(:root :divider)) (s260-typed-idle-unit engine cold))
          (equal (s260-engine-edge engine cold 1 0 0 x d 0) (cons 1 cold)))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
      :use ((:instance s260-no-request-means-arbitrary-operand-bus (regs cold) (rst 1) (cut 0) (consume 0)
                    (old-x x) (old-d d) (x 0) (d 0)))
      :in-theory (e/d (s260-engine-edge s260-typed-idle-unit s14-root-idle-inputsp)
              (s14-root-cold s14-div-cold s14-root-edge s14-div-edge s14-root-wordsp s14-div-idle-inputsp nth bitp unsigned-byte-p)))
      ("Subgoal 2" :use ((:instance s14-root-physical-idle-and-accept (rad 0) (iter (nth 1 cold)) (shift (nth 2 cold)) (remn (nth 3 cold)) (root (nth 4 cold)) (value (nth 6 cold)) (fault (nth 7 cold)))
                          (:instance s14-div-physical-idle-and-accept (x 0) (d 0) (iter (nth 1 cold)) (neg (nth 2 cold)) (zero (nth 3 cold)) (divisor (nth 4 cold)) (shift (nth 5 cold)) (q (nth 6 cold)) (remn (nth 7 cold)) (value (nth 9 cold)) (fault (nth 10 cold)))))
      ("Subgoal 1" :use ((:instance s14-root-physical-idle-and-accept (rad 0) (iter (nth 1 cold)) (shift (nth 2 cold)) (remn (nth 3 cold)) (root (nth 4 cold)) (value (nth 6 cold)) (fault (nth 7 cold)))
                          (:instance s14-div-physical-idle-and-accept (x 0) (d 0) (iter (nth 1 cold)) (neg (nth 2 cold)) (zero (nth 3 cold)) (divisor (nth 4 cold)) (shift (nth 5 cold)) (q (nth 6 cold)) (remn (nth 7 cold)) (value (nth 9 cold)) (fault (nth 10 cold)))))))
(defthmd s260-unselected-unit-sees-no-request-or-consume
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 4 op) (member-eq engine '(:root :divider))
                (not (equal op (s260-engine-op engine)))
                (equal (s260-port-values (s260-slot-contacts) pre) (list 1 0 1 0 age op)))
    (and (equal (s260-engine-pin engine "request_valid_i" pre) 0) (equal (s260-engine-pin engine "response_ready_i" pre) 0)
         (equal (s260-engine-pin engine "cancel_i" pre) 0))))
 :hints (("Goal" :do-not '(preprocess) :cases ((eq engine :root))
     :use ((:instance s260-request-pair-on-source (rst 1) (cancel 0) (busy 1) (fault 0))
           (:instance s14-slow-engine-issue-and-consume-from-the-core (rst 1) (cancel 0) (busy 1) (fault 0))
           s260-unit-inherited-reset-and-cancel)
     :in-theory (union-theories '(s260-pair-of-request-samples s260-slot-contact-values s260-engine-op member-equal
             endp atom eq eql (:e bitp) (:e equal) (:e consp) (:e car) (:e cdr) cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm s260-ready-inactive-unit-preserves-all-registers-on-a-running-clock
 (b* ((pins (list 1 rx)) ((mv next sample &) (s260-instrumented-rise prior pins fixed)) (cold (s260-saved-engine engine prior fixed)))
  (implies (and (bitp rx) (member-eq engine '(:root :divider)) (unsigned-byte-p 7 age) (unsigned-byte-p 4 op)
        (not (equal op (s260-engine-op engine))) (s260-typed-idle-unit engine cold)
        (equal (s260-port-values (s260-slot-contacts) sample) (list 1 0 1 0 age op)))
    (equal (s260-saved-engine engine next fixed) cold)))
 :hints (("Goal" :do-not '(preprocess) :use
  ((:instance s260-unselected-unit-sees-no-request-or-consume (pins (list 1 rx)))
   (:instance s260-saved-unit-on-source-edge (pins (list 1 rx)))
   (:instance s260-slow-registers-cross-the-clock (pins (list 1 rx)))
   (:instance s260-typed-idle-unit-retains-its-registers-when-another-opcode-runs
     (cold (s260-saved-engine engine prior fixed)) (x (s260-unit-x engine (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
     (d (s260-engine-pin engine "request_denominator_i" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
   :in-theory (union-theories '((:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

(defun s260-program-opcodes-are-four-bit-words (insns)
 (if (atom insns) t
   (and (unsigned-byte-p 4 (s14-op-code (caar insns) *s14-operation-order*))
        (s260-program-opcodes-are-four-bit-words (cdr insns)))))
(defthmd s260-indexed-opcode-in-checked-program
 (implies (and (natp pc) (< pc (len insns)) (s260-program-opcodes-are-four-bit-words insns))
          (unsigned-byte-p 4 (s14-op-code (car (nth pc insns)) *s14-operation-order*)))
 :hints (("Goal" :induct (nth pc insns) :in-theory (disable s14-op-code unsigned-byte-p))))
(defthmd s260-current-program-opcode-fits-its-wire
 (implies (and (natp pc) (< pc 104)) (unsigned-byte-p 4 (s14-op-code (car (s260-address-instruction pc)) *s14-operation-order*)))
 :hints (("Goal" :use ((:instance s260-indexed-opcode-in-checked-program (insns *s14-pc-insns*)))
    :in-theory (union-theories '(s260-address-instruction (:e s260-program-opcodes-are-four-bit-words) (:e len)) (theory 'minimal-theory)))))
(defthmd s260-aligned-transaction-has-a-four-bit-operation
 (implies (s260-core-matches-running-model prior fixed s rom)
          (unsigned-byte-p 4 (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*)))
 :hints (("Goal" :do-not '(preprocess)
    :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 1))
          (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
          (:instance s260-current-program-opcode-fits-its-wire (pc (nth 2 (s260-saved-cursor prior fixed)))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor s260-model-transaction-names-its-instruction-op
                                 (:e bitp)) (theory 'minimal-theory)))))
(defund s260-engine-operation (engine) (if (eq engine :root) :isqrt :div))
(defthmd s260-other-operations-do-not-encode-a-request-for-the-unit
 (implies (not (equal op (s260-engine-operation engine)))
          (not (equal (s14-op-code op *s14-operation-order*) (s260-engine-op engine))))
 :hints (("Goal" :in-theory (enable s260-engine-operation s260-engine-op s14-op-code))))
(defthm s260-a-different-running-reference-operation-leaves-the-real-idle-unit-unchanged
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (cold (s260-saved-engine engine prior fixed)))
  (implies (and (bitp rx) (equal (s260-pin "clear" pre) 0) (s260-core-matches-running-model prior fixed s rom)
                (member-eq engine '(:root :divider)) (s260-typed-idle-unit engine cold)
                (not (equal (car (acl2::m5d-inflight rom s)) (s260-engine-operation engine))))
    (equal (s260-saved-engine engine next fixed) cold)))
 :hints (("Goal" :do-not '(preprocess)
     :use (s260-on-each-uncancelled-running-clock-the-iterative-unit-controls-come-from-the-real-instruction
           s260-aligned-transaction-has-a-four-bit-operation
           (:instance s260-other-operations-do-not-encode-a-request-for-the-unit (op (car (acl2::m5d-inflight rom s))))
           (:instance s260-ready-inactive-unit-preserves-all-registers-on-a-running-clock
             (age (acl2::tp-get :age s)) (op (s14-op-code (car (acl2::m5d-inflight rom s)) *s14-operation-order*))))
    :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-any-instruction-engine-clock-at-its-true-age
 (b* ((age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)) (final (1- (acl2::tp-slot (car tx))))
      ((mv next & commit) (acl2::tp-engine rom s)))
  (implies (and (natp age) (or (zp age) (equal (acl2::tp-get :txn s) tx)))
     (and (equal (acl2::tp-get :age next) (if (equal age final) 0 (1+ age)))
          (implies (not (equal age final))
            (and (not commit) (equal (acl2::tp-get :plan next) (acl2::tp-get :plan s))
                 (equal (acl2::tp-get :index next) (acl2::tp-get :index s))
                 (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s))
                 (equal (acl2::tp-get :tape next) (acl2::tp-get :tape s)))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((zp (acl2::tp-get :age s)))
    :in-theory (union-theories '(acl2::tp-engine acl2::m5d-inflight acl2::tp-reply s260-reference-get-after-set
         natp nfix mv-nth (:e binary-+) (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-actual-reference-clock-finishes-or-advances-the-current-instruction
 (b* ((p (list 1 rx)) (age (acl2::tp-get :age s)) (tx (acl2::m5d-inflight rom s)) (final (1- (acl2::tp-slot (car tx))))
      ((mv next & commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
     (and (equal (acl2::tp-get :age next) (if (equal age final) 0 (1+ age)))
          (implies (not (equal age final)) (and (not commit) (equal (acl2::m5d-inflight rom next) tx))))))
 :hints (("Goal" :do-not '(preprocess)
   :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
         (:instance s260-any-instruction-engine-clock-at-its-true-age (s (s260-receiving-reference s rx))))
   :in-theory (union-theories '(acl2::m5d-engine-valid acl2::m5d-inflight s260-receiving-keeps-engine-field natp nfix eq (:e equal))
                              (theory 'minimal-theory)))))
(defthmd s260-permitted-released-clock-has-a-low-clear-contact
 (b* ((pre (mv-nth 1 (s260-service-rise prior p fixed))))
  (implies (and (equal (car p) 1) (bitp (cadr p)) (s260-compute-edge-permitted-p pre))
           (equal (s260-pin "clear" pre) 0)))
 :hints (("Goal" :use ((:instance s260-running-reset-and-cancel-contacts (pins p)))
     :in-theory (union-theories '(s260-compute-edge-permitted-p (:e bitp)) (theory 'minimal-theory)))))
(defthmd s260-each-permitted-segment-is-released-and-has-no-clear
 (implies (s260-compute-segment-p pins prior fixed) (s260-released-before-clear-p pins prior fixed))
 :hints (("Goal" :induct (s260-compute-segment-p pins prior fixed)
   :in-theory (union-theories '(s260-compute-segment-p s260-released-before-clear-p s260-permitted-released-clock-has-a-low-clear-contact
                    endp atom) (theory 'minimal-theory)))) )
(defund s260-slot-control-position (age tx prior fixed rom s)
 (if (equal age (acl2::tp-slot (car tx)))
     (equal (acl2::tp-get :age s) 0)
   (and (equal (acl2::tp-get :age s) age) (equal (acl2::m5d-inflight rom s) tx)
        (s260-core-matches-running-model prior fixed s rom))))
(defthmd s260-slot-control-position-on-the-next-clock
 (b* ((p (list 1 rx)) ((mv next pre &) (s260-service-rise prior p fixed)) (model (mv-nth 0 (acl2::tp-cycle p edge rom s)))
      (size (acl2::tp-slot (car tx))))
  (implies (and (bitp rx) (natp age) (< age size) (s260-slot-control-position age tx prior fixed rom s)
                (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)))
           (s260-slot-control-position (1+ age) tx next fixed rom model)))
 :hints (("Goal" :do-not '(preprocess) :use
   (s260-actual-reference-clock-finishes-or-advances-the-current-instruction
    stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit)
  :in-theory (e/d (s260-slot-control-position s260-core-matches-running-model)
     (acl2::tp-slot acl2::m5d-inflight acl2::tp-get s14-progress-domain acl2::m5d-engine-valid s260-saved-cursor
      acl2::m5d-logical-cursor acl2::m5d-reference-cursor s260-service-rise acl2::tp-cycle s260-reference-cancel-p s260-compute-edge-permitted-p s260-core-pin)))))

(defthmd s260-slot-with-an-unselected-unit-on-a-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (model (mv-nth 0 (acl2::tp-cycle p edge rom s))) (size (acl2::tp-slot (car tx)))
      (cold (s260-saved-engine engine prior fixed)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (not (s260-reference-cancel-p s))
                (natp age) (< age size) (s260-slot-control-position age tx prior fixed rom s) (s260-compute-edge-permitted-p pre)
                (member-eq engine '(:root :divider)) (not (equal (car tx) (s260-engine-operation engine))) (s260-typed-idle-unit engine cold))
       (and (s260-slot-control-position (1+ age) tx next fixed rom model) (equal (s260-saved-engine engine next fixed) cold))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-binary-pin-is-a-pair s260-permitted-released-clock-has-a-low-clear-contact
   (:instance s260-slot-control-position-on-the-next-clock (rx (cadr p)))
   (:instance s260-a-different-running-reference-operation-leaves-the-real-idle-unit-unchanged (rx (cadr p))))
  :in-theory (union-theories '(s260-slot-control-position natp car-cons cdr-cons (:e bitp) (:e equal)) (theory 'minimal-theory)))))
(defthm s260-splitting-one-clock-from-a-bounded-instruction-prefix
 (implies (and (natp age) (natp n) (<= (+ age (1+ n)) size))
   (and (< age size) (natp (1+ age)) (<= (+ (1+ age) n) size) (equal (+ age (1+ n)) (+ (1+ age) n))))
 :rule-classes nil)
(defthm s260-every-clock-of-another-instruction-preserves-the-unselected-idle-unit
 (b* ((n (len pins)) (end (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s))
      (cold (s260-saved-engine engine prior fixed)))
  (implies (and (natp age) (<= (+ age n) (acl2::tp-slot (car tx))) (s260-slot-control-position age tx prior fixed rom s)
                (member-eq engine '(:root :divider)) (not (equal (car tx) (s260-engine-operation engine)))
                (s260-typed-idle-unit engine cold) (acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                (s260-model-without-cancel pins edge rom s))
    (and (equal (s260-saved-engine engine end fixed) cold) (s260-slot-control-position (+ age n) tx end fixed rom model))))
 :hints (("Goal" :induct (s260-iterative-slot-induction pins prior fixed edge rom s age)
   :in-theory (union-theories '(s260-iterative-slot-induction endp atom) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use ((:instance s260-slot-with-an-unselected-unit-on-a-pin-pair (p (car pins)))
     (:instance s260-splitting-one-clock-from-a-bounded-instruction-prefix (n (len (cdr pins))) (size (acl2::tp-slot (car tx)))))
   :expand ((len pins) (acl2::tp-pins-p pins) (s260-model-without-cancel pins edge rom s) (s260-compute-segment-p pins prior fixed)
      (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s))
   :in-theory (union-theories '(endp atom s260-same-service-state natp (:type-prescription len) (:e equal) (:e bitp) car-cons cdr-cons)
                             (theory 'minimal-theory)))
 ("Subgoal *1/1" :expand ((len pins) (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s))
   :in-theory (union-theories '(endp atom s260-age-plus-zero-is-the-age) (theory 'minimal-theory)))) :rule-classes nil)
