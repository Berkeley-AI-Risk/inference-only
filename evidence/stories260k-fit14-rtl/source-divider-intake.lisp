(in-package "SV")

(include-book "source-running-divider-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-defined-before-read" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-running-row-is-the-exact-register-target
 (b* ((row (s14-progress-row q 91)) (obs (car row)))
  (implies (and (equal q (s260-running-tuple q)) (s14-progress-domain q) (equal (nth 5 obs) 0) (equal (nth 6 obs) 0))
   (equal (cadr row) (acl2::m5d-pc-target (nth 2 q) (nth 3 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (nth 9 q)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status 91) (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
   :in-theory (union-theories '(s260-running-tuple (:e unsigned-byte-p)) (theory 'minimal-theory)))))
(defthmd s260-release-advances-the-actual-controller-registers
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (q (s260-saved-cursor prior fixed)))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
    (equal (s260-saved-cursor next fixed) (acl2::m5d-pc-target (nth 2 q) (nth 3 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (nth 9 q)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
    (:instance s260-row-control-and-fault-flags (pins (list 1 rx))) (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
    (:instance s260-measured-cursor-is-a-tuple (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
    (:instance s260-running-row-is-the-exact-register-target (q (s260-saved-cursor prior fixed))))
   :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-early-ages-are-interior-to-every-program-slot
 (implies (and (natp age) (< age 2)) (< (1+ age) (acl2::m5d-pc-slot pc ell pos)))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-pc-slot acl2::tp-slot natp) (theory 'minimal-theory)))))
(defthmd s260-literal-clock-target-at-fetch-and-next-edge
 (implies (and (natp age) (< age 2))
    (equal (acl2::m5d-pc-target pc age i j k ell pos limit) (list 1 0 pc (1+ age) i j k ell pos limit)))
 :hints (("Goal" :use (s260-early-ages-are-interior-to-every-program-slot)
    :in-theory (union-theories '(acl2::m5d-pc-target acl2::m5d-pc-class eq eql (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-intake-fields-of-the-canonical-target
 (implies (equal v (list 1 0 pc age i j k ell pos limit))
    (and (equal (nth 2 v) pc) (equal (nth 3 v) age) (equal (nth 4 v) i)))
 :hints (("Goal" :in-theory (enable s260-run-nth-cons))))
(defthmd s260-first-two-clocks-keep-pc-and-index
 (b* ((pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) (q (s260-saved-cursor prior fixed)) (q1 (s260-saved-cursor next fixed)))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre)
                (natp (nth 3 q)) (< (nth 3 q) 2))
    (and (equal (nth 2 q1) (nth 2 q)) (equal (nth 3 q1) (1+ (nth 3 q))) (equal (nth 4 q1) (nth 4 q)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-release-advances-the-actual-controller-registers (:instance s260-intake-fields-of-the-canonical-target
    (v (s260-saved-cursor (mv-nth 0 (s260-service-rise prior (list 1 rx) fixed)) fixed))
    (pc (nth 2 (s260-saved-cursor prior fixed))) (age (1+ (nth 3 (s260-saved-cursor prior fixed))))
    (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
    (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed))))
    (:instance s260-literal-clock-target-at-fetch-and-next-edge (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed)))))
   :in-theory (union-theories '(s260-run-nth-cons (:e binary-+) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-reference-minimum-slot-length
 (< 2 (1- (acl2::tp-slot op)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-slot (:e binary-+) (:e <)) (theory 'minimal-theory)))))
(defthmd s260-engine-before-issue-changes-only-age-and-captured-transaction
 (b* ((age (acl2::tp-get :age s)) ((mv next & commit) (acl2::tp-engine rom s)))
  (implies (and (natp age) (< age 2))
   (and (not commit) (equal (acl2::tp-get :age next) (1+ age)) (equal (acl2::tp-get :plan next) (acl2::tp-get :plan s))
        (equal (acl2::tp-get :index next) (acl2::tp-get :index s)) (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s))
        (equal (acl2::tp-get :tape next) (acl2::tp-get :tape s)))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine acl2::tp-slot s260-reference-get-after-set
          natp nfix mv-nth (:e binary-+) (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-model-keeps-the-transaction-through-operand-intake
 (b* ((age (acl2::tp-get :age s)) ((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)) (natp age) (< age 2))
   (and (not commit) (equal (acl2::tp-get :age next) (1+ age)) (equal (acl2::m5d-inflight rom next) (acl2::m5d-inflight rom s)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
   (:instance s260-engine-before-issue-changes-only-age-and-captured-transaction (s (s260-receiving-reference s rx))))
   :in-theory (union-theories '(acl2::m5d-inflight s260-receiving-keeps-engine-field eq (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-synchronized-intake-clock
 (b* ((age (acl2::tp-get :age s)) (pins (list 1 rx)) ((mv next pre &) (s260-service-rise prior pins fixed)) ((mv model & &) (acl2::tp-cycle pins edge rom s))
    (q (s260-saved-cursor prior fixed)) (q1 (s260-saved-cursor next fixed)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
          (natp age) (< age 2))
    (and (s260-core-matches-running-model next fixed model rom) (equal (nth 2 q1) (nth 2 q)) (equal (nth 4 q1) (nth 4 q))
        (equal (acl2::tp-get :age model) (1+ age)) (equal (acl2::m5d-inflight rom model) (acl2::m5d-inflight rom s)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-running-model-keeps-the-transaction-through-operand-intake
     stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
     stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode s260-first-two-clocks-keep-pc-and-index)
    :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory)))))

(defund s260-variable-divisor-key (pc i)
 (cond ((member-equal pc '(8 65 96)) '(:den)) ((equal pc 52) (list :sum (floor i 8))) ((equal pc 82) '(:a)) (t nil)))
(defund s260-variable-divisor-width (pc)
 (cond ((equal pc 52) 40) ((equal pc 82) 64) (t 48)))
(defund s260-fetched-divisor-word (pc snap)
 (s260-core-pin (cond ((equal pc 52) "sum_q") ((equal pc 82) "a_operand") (t "den_operand")) snap))
(defund s260-variable-divider-site-p (pc) (member-equal pc '(8 52 65 82 96)))
(defthmd s260-actual-variable-divisor-instructions
 (implies (s260-variable-divider-site-p pc)
   (and (eq (car (s260-address-instruction pc)) :div) (consp (cddr (s260-address-instruction pc)))
        (consp (cdddr (s260-address-instruction pc)))
        (equal (cadddr (s260-address-instruction pc))
          (cond ((equal pc 52) '(:sum (acl2::head acl2::i))) ((equal pc 82) '(:a)) (t '(:den))))))
 :hints (("Goal" :in-theory (enable s260-variable-divider-site-p s260-address-instruction member-equal))))
(defthmd s260-model-selects-the-second-ram-argument
 (implies (and (consp args) (consp (cadr args)))
   (and (member-equal (cadr (acl2::tp-args args env ram rom tape)) (acl2::tp-args args env ram rom tape))
        (equal (caadr (acl2::tp-args args env ram rom tape)) (acl2::tp-address (cadr args) env))))
 :hints (("Goal" :expand ((acl2::tp-args args env ram rom tape) (acl2::tp-args (cdr args) env ram rom tape))
     :in-theory (union-theories '(member-equal atom (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-index-at-each-variable-division
 (implies (and (natp i) (s260-variable-divider-site-p pc))
   (equal (acl2::tp-address (cadddr (s260-address-instruction pc)) (s260-reference-index-env i j k ell pos))
          (s260-variable-divisor-key pc i)))
 :hints (("Goal" :use (s260-actual-variable-divisor-instructions)
    :in-theory (e/d (s260-reference-index-env s260-variable-divisor-key s260-variable-divider-site-p member-equal
       acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get) (s260-address-instruction floor)))))
(defthmd s260-model-at-a-variable-divider-selects-its-physical-storage-key
 (let* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)) (pair (cadr (cadr tx))))
  (implies (and (natp i) (s260-variable-divider-site-p pc))
    (and (eq (car tx) :div) (member-equal pair (cadr tx)) (equal (car pair) (s260-variable-divisor-key pc i)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-actual-variable-divisor-instructions s260-source-index-at-each-variable-division
    (:instance s260-simple-root-and-divider-transaction-arguments (ins (s260-address-instruction pc)) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-model-selects-the-second-ram-argument (args (cddr (s260-address-instruction pc))) (env (s260-reference-index-env i j k ell pos))))
   :in-theory (union-theories '(s260-model-transaction-at-source-site s260-opcode-of-any-transaction eq (:e member-equal) (:e consp)) (theory 'minimal-theory)))))
(defthmd s260-variable-divisor-pair-is-the-current-model-read
 (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q)) (i (nth 4 q)) (tx (acl2::m5d-inflight rom s)) (pair (cadr (cadr tx))))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (s260-variable-divider-site-p pc))
    (and (eq (car tx) :div) (member-equal pair (cadr tx)) (equal (car pair) (s260-variable-divisor-key pc i)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
    (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
    (:instance s260-model-at-a-variable-divider-selects-its-physical-storage-key (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
       (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
       (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
   :in-theory (union-theories '(s260-site-transaction-for-cursor s260-core-matches-running-model acl2::m5d-live-coordinate-p (:e bitp))
     (theory 'minimal-theory)))))

(defund s260-divisor-capture-paths (pc)
 (list (cons "core" (cond ((equal pc 52) "sum_q") ((equal pc 82) "a_operand") (t "den_operand")))))
(defund s260-saved-divisor-capture (pc prior fixed) (car (s260-register-view (s260-divisor-capture-paths pc) prior fixed)))
(defthmd s260-divider-capture-paths-persist
 (let ((p (s260-divisor-capture-paths pc)))
   (and (s260-high-regs-preserved-p p (cadr (s260-machine)) (car (s260-machine)))
        (s260-low-regs-ignore-rx-p p (cadr (s260-machine)))))
 :hints (("Goal" :cases ((equal pc 52) (equal pc 82))
   :in-theory (union-theories '(s260-divisor-capture-paths (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p)
       (:e equal) (:e s260-machine) (:e car) (:e cdr) (:e cons)) (theory 'minimal-theory)))))
(defthmd s260-divisor-capture-path-sample
 (equal (s260-port-values (s260-divisor-capture-paths pc) snap) (list (s260-fetched-divisor-word pc snap)))
 :hints (("Goal" :in-theory (enable s260-divisor-capture-paths s260-fetched-divisor-word s260-core-pin s260-pin s260-port-values))))
(defthmd s260-divisor-operand-register-carries-between-samples
 (b* (((mv next pre post) (s260-service-rise prior pins fixed)) ((mv & pres posts) (s260-instrumented-rise prior pins fixed)))
   (and (equal (s260-saved-divisor-capture pc next fixed) (s260-fetched-divisor-word pc post))
        (equal (s260-fetched-divisor-word pc posts) (s260-fetched-divisor-word pc post))
        (equal (s260-fetched-divisor-word pc pres) (s260-fetched-divisor-word pc pre))
        (implies (equal (car pins) 1) (equal (s260-fetched-divisor-word pc pre) (s260-saved-divisor-capture pc prior fixed)))))
 :hints (("Goal" :use (s260-divider-capture-paths-persist
     (:instance s260-saved-registers-match-last-edge (paths (s260-divisor-capture-paths pc)))
     (:instance s260-released-pre-matches-saved-registers (paths (s260-divisor-capture-paths pc)))
     (:instance s260-original-groups-on-both-edges (paths (s260-divisor-capture-paths pc))))
   :in-theory (union-theories '(s260-high-regs-preserved-p s260-saved-divisor-capture s260-divisor-capture-path-sample
               cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-selected-divisor-data-pins
 (and (equal (s260-scalar-sampled-word :den t snap) (s260-core-pin "den_operand" snap))
      (equal (s260-scalar-sampled-word :a t snap) (s260-core-pin "a_operand" snap))
      (equal (s260-ordinary-q :sum snap) (s260-core-pin "sum_q" snap)))
 :hints (("Goal" :in-theory (enable s260-scalar-sampled-word s260-scalar-output-name s260-ordinary-q s260-array-q-key s260-core-pin s260-pin))))
(defthmd s260-zeroextend-and-concat-an-integer-word
 (implies (and (posp width) (integerp x))
    (and (equal (4vec-zero-ext width (loghead width x)) (loghead width x)) (equal (4vec-concat width (loghead width x) 0) (loghead width x))))
 :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))))
(defthmd s260-divider-one-clock-after-fetch-holds-the-source-word
 (b* ((pins (list 1 rx)) ((mv & pre post) (s260-service-rise prior pins fixed)) (width (s260-variable-divisor-width pc)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
     (equal (acl2::tp-get :age s) 1) (integerp value) (equal (s260-fetched-divisor-word pc pre) (loghead width value)))
   (equal (s260-fetched-divisor-word pc post) (loghead width value))))
 :hints (("Goal" :cases ((equal pc 52) (equal pc 82)) :do-not '(preprocess)
   :use ((:instance stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result (bank :den))
         (:instance stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result (bank :a))
         (:instance stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction (bank :sum) (probe 0)))
   :in-theory (union-theories '(s260-variable-divisor-width s260-fetched-divisor-word s260-selected-divisor-data-pins s260-zeroextend-and-concat-an-integer-word
      (:e s260-scalar-key-p) (:e s260-scalar-width) (:e s260-ordinary-description) (:e posp) (:e natp) (:e <) (:e equal) (:e car) (:e cdr)
        car-cons cdr-cons) (theory 'minimal-theory)))))

(defthm s260-variable-divisor-delivery-from-fetch-to-issue
 (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
      ((mv s1 pre0 &) (s260-service-rise prior p0 fixed)) ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
      (fetch (mv-nth 2 (s260-instrumented-rise prior p0 fixed))) (issue (mv-nth 1 (s260-service-rise s2 p2 fixed)))
      (m1 (mv-nth 0 (acl2::tp-cycle p0 edge rom s))) (m2 (mv-nth 0 (acl2::tp-cycle p1 (1+ edge) rom m1)))
      (pc (nth 2 (s260-saved-cursor prior fixed))) (width (s260-variable-divisor-width pc)))
   (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (s260-core-matches-running-model prior fixed s rom)
           (equal (acl2::tp-get :age s) 0) (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
           (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1)))
     (and (s260-core-matches-running-model s2 fixed m2 rom) (equal (s260-core-pin "pc" issue) pc)
          (equal (s260-core-pin "age" issue) 2) (equal (acl2::m5d-inflight rom m2) (acl2::m5d-inflight rom s))
          (implies (and (integerp value) (equal (s260-fetched-divisor-word pc fetch) (loghead width value)))
             (equal (s260-fetched-divisor-word pc issue) (loghead width value))))))
 :hints (("Goal" :do-not '(preprocess) :use
    ((:instance s260-synchronized-intake-clock (rx fetch-rx))
     (:instance s260-synchronized-intake-clock (rx wait-rx) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))) (edge (1+ edge)))
     (:instance s260-divisor-operand-register-carries-between-samples (pc (nth 2 (s260-saved-cursor prior fixed))) (pins (list 1 fetch-rx)))
     (:instance s260-divisor-operand-register-carries-between-samples (pc (nth 2 (s260-saved-cursor prior fixed))) (pins (list 1 wait-rx)) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))))
     (:instance s260-divisor-operand-register-carries-between-samples (pc (nth 2 (s260-saved-cursor prior fixed))) (pins (list 1 issue-rx)) (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))))
     (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx issue-rx) (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))) (s (mv-nth 0 (acl2::tp-cycle (list 1 wait-rx) (1+ edge) rom (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))))))
     (:instance s260-running-pre-pins-identify-their-program-point (rx issue-rx) (prior (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)) (list 1 wait-rx) fixed))))
     (:instance s260-divider-one-clock-after-fetch-holds-the-source-word (pc (nth 2 (s260-saved-cursor prior fixed))) (rx wait-rx) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
   :in-theory (union-theories '((:e natp) (:e <) (:e binary-+) car-cons cdr-cons)
                       (theory 'minimal-theory)))) :rule-classes nil)
