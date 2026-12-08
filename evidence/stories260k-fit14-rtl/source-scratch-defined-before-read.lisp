(in-package "SV")

(include-book "source-running-scratch-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-plans/native-scratch-cold-plans" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; The released cold-plan analysis starts with an empty set of initialized words.
; Use its logical block check on the remaining suffix of the actual TP-CYCLE state.
(defund s260-cold-suffix (p n marks)
 (if (endp p) (equal n 0)
  (let* ((b (car p)) (num (acl2::tp-count b)) (r (acl2::s14-cold-block (- num n) b marks)))
    (and (acl2::m5d-positive-blocks p) (natp n) (< n num) (car r) (car (acl2::s14-cold-plan (cdr p) (cdr r)))))))
(defthmd s260-cold-suffix-at-block-start
 (implies (acl2::m5d-positive-blocks p) (iff (s260-cold-suffix p 0 marks) (car (acl2::s14-cold-plan p marks))))
 :hints (("Goal" :cases ((consp p)) :expand ((acl2::s14-cold-plan p marks) (acl2::s14-cold-plan nil marks) (acl2::m5d-positive-blocks p))
    :in-theory (e/d (s260-cold-suffix) (acl2::tp-count acl2::s14-cold-block acl2::s14-cold-plan acl2::m5d-positive-blocks)))))
(defthmd s260-cold-one-decoded-operation
 (let ((dec (acl2::tp-decode block (- (acl2::tp-count block) left))))
  (implies (posp left)
   (equal (acl2::s14-cold-block left block marks)
    (and (acl2::s14-ready-scratch-args (cddar dec) (cadr dec) marks)
         (acl2::s14-cold-block (1- left) block (acl2::s14-marks-after-instruction dec marks)))) ))
 :hints (("Goal" :expand ((acl2::s14-cold-block left block marks))
     :in-theory (e/d (acl2::s14-marks-after-instruction) (acl2::s14-cold-block acl2::tp-decode acl2::tp-count
       acl2::s14-outside-scratch acl2::tp-address acl2::s14-mark-word acl2::s14-ready-scratch-args)))))
(defthmd s260-cold-empty-block
 (equal (acl2::s14-cold-block 0 block marks) (cons t marks))
 :hints (("Goal" :expand ((acl2::s14-cold-block 0 block marks)))))
(defthmd s260-cold-ready-at-instruction
 (let ((dec (acl2::tp-decode (car p) n)))
  (implies (and (consp p) (s260-cold-suffix p n marks)) (acl2::s14-ready-scratch-args (cddar dec) (cadr dec) marks)))
 :hints (("Goal" :use ((:instance s260-cold-one-decoded-operation (left (- (acl2::tp-count (car p)) n)) (block (car p))))
    :expand ((acl2::m5d-positive-blocks p))
    :in-theory (e/d (s260-cold-suffix) (acl2::s14-cold-block acl2::s14-cold-plan acl2::tp-count acl2::tp-decode acl2::m5d-positive-blocks
      acl2::s14-mark-word acl2::s14-ready-scratch-args acl2::s14-outside-scratch acl2::tp-address)) :do-not-induct t)))
(defthmd s260-cold-suffix-advance
 (b* ((dec (acl2::tp-decode (car p) n)) (at-end (equal (1+ n) (acl2::tp-count (car p)))))
  (implies (and (consp p) (s260-cold-suffix p n marks))
     (s260-cold-suffix (if at-end (cdr p) p) (if at-end 0 (1+ n)) (acl2::s14-marks-after-instruction dec marks))))
 :hints (("Goal" :cases ((equal (1+ n) (acl2::tp-count (car p)))) :do-not-induct t)
    ("Subgoal 1" :use ((:instance s260-cold-one-decoded-operation (left 1) (block (car p)))
             (:instance s260-cold-suffix-at-block-start (p (cdr p)) (marks (acl2::s14-marks-after-instruction (acl2::tp-decode (car p) n) marks))))
     :expand ((s260-cold-suffix p n marks) (acl2::m5d-positive-blocks p))
     :in-theory (e/d (s260-cold-empty-block) (s260-cold-suffix acl2::s14-marks-after-instruction acl2::s14-cold-block acl2::s14-cold-plan
                acl2::m5d-positive-blocks acl2::tp-count acl2::tp-decode acl2::s14-ready-scratch-args)))
    ("Subgoal 2" :use ((:instance s260-cold-one-decoded-operation (left (- (acl2::tp-count (car p)) n)) (block (car p))))
     :expand ((acl2::m5d-positive-blocks p))
     :in-theory (e/d (s260-cold-suffix) (acl2::s14-marks-after-instruction acl2::s14-cold-block acl2::s14-cold-plan
                acl2::m5d-positive-blocks acl2::tp-count acl2::tp-decode acl2::s14-ready-scratch-args)))))
(defthmd s260-cold-suffix-on-service-launch
 (implies (and (natp start) (posp count) (<= (+ start count) 128)) (s260-cold-suffix (acl2::tp-plan start count) 0 nil))
 :hints (("Goal" :use ((:instance acl2::s14-every-nonempty-original-plan-reads-ordinary-scratch-only-after-it-writes-it (acl2::start start) (acl2::count count))
      (:instance acl2::m5d-generated-plan-contains-only-live-blocks (acl2::pos start) (acl2::n count))
      (:instance s260-cold-suffix-at-block-start (p (acl2::tp-plan start count)) (marks nil)))
    :in-theory (theory 'minimal-theory))))

(defund s260-cold-service-cursor (s marks)
 (s260-cold-suffix (acl2::tp-get :plan s) (nfix (acl2::tp-get :index s)) marks))
(defund s260-cold-current-decode (s)
 (acl2::tp-decode (car (acl2::tp-get :plan s)) (nfix (acl2::tp-get :index s))))
(defund s260-cold-marker-step (rom s marks)
 (let ((tx (acl2::m5d-inflight rom s)))
  (if (equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car tx))))
      (acl2::s14-marks-after-instruction (s260-cold-current-decode s) marks) marks)))
(defthmd s260-engine-cold-cursor-fields
 (b* ((model (mv-nth 0 (acl2::tp-engine rom s))) (tx (s260-reference-inflight-transaction rom s))
      (p (acl2::tp-get :plan s)) (n (nfix (acl2::tp-get :index s))) (age (nfix (acl2::tp-get :age s)))
      (store (equal age (1- (acl2::tp-slot (car tx))))) (end (equal (1+ n) (acl2::tp-count (car p)))))
  (and (equal (acl2::tp-get :plan model) (if (and store end) (cdr p) p))
       (equal (nfix (acl2::tp-get :index model)) (if store (if end 0 (1+ n)) n))))
 :hints (("Goal" :do-not '(preprocess) :in-theory (union-theories '(s260-reference-inflight-transaction acl2::tp-engine acl2::tp-reply
      s260-reference-get-after-set mv-nth (:e mv-nth) (:e equal) (:e zp) (:e nth) car-cons cdr-cons nfix natp) (theory 'minimal-theory)))))
(defthmd s260-service-cold-cursor-fields
 (b* ((model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))) (tx (acl2::m5d-inflight rom s)) (p (acl2::tp-get :plan s))
      (n (nfix (acl2::tp-get :index s))) (store (equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car tx))))) (end (equal (1+ n) (acl2::tp-count (car p)))))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
   (and (equal (acl2::tp-get :plan model) (if (and store end) (cdr p) p))
        (equal (nfix (acl2::tp-get :index model)) (if store (if end 0 (1+ n)) n)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
       (:instance s260-engine-cold-cursor-fields (s (s260-receiving-reference s rx)))
       (:instance s260-valid-reference-uses-the-current-transaction (s (s260-receiving-reference s rx))))
    :in-theory (union-theories '(s260-reference-engine-commutes-with-serial-fields s260-receiving-keeps-engine-field eq (:e equal) natp nfix) (theory 'minimal-theory)))))
(defthmd s260-cold-marker-advances-with-tp-cycle
 (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)) (s260-cold-service-cursor s marks))
    (s260-cold-service-cursor (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)) (s260-cold-marker-step rom s marks)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-service-cold-cursor-fields s260-validated-engine-has-a-plan
      (:instance s260-cold-suffix-advance (p (acl2::tp-get :plan s)) (n (nfix (acl2::tp-get :index s)))))
   :in-theory (union-theories '(s260-cold-service-cursor s260-cold-marker-step s260-cold-current-decode) (theory 'minimal-theory)))))
(defthmd s260-cold-key-injective
 (implies (and (true-listp a) (consp a) (true-listp b) (consp b))
   (equal (and (equal (acl2::s14-cold-group a) (acl2::s14-cold-group b)) (equal (acl2::s14-cold-bit a) (acl2::s14-cold-bit b))) (equal a b)))
 :hints (("Goal" :use (s260-split-keys-identify-the-same-ram-word)
    :in-theory (union-theories '(acl2::s14-cold-group acl2::s14-cold-bit cons-equal natp nfix (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-marked-probe-after-a-store
 (implies (and (true-listp addr) (consp addr) (true-listp dst) (consp dst))
   (equal (acl2::s14-word-defined addr (acl2::s14-mark-word dst marks)) (or (acl2::s14-word-defined addr marks) (equal addr dst))))
 :hints (("Goal" :use ((:instance acl2::s14-exact-definition-after-a-cold-shadow-store (acl2::a addr) (acl2::b dst) (acl2::marks marks))
       (:instance s260-cold-key-injective (a addr) (b dst)))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-transaction-destination-of-current-decode
 (let ((dec (s260-cold-current-decode s)))
   (equal (nth 2 (acl2::m5d-inflight rom s)) (acl2::tp-address (cadar dec) (cadr dec))))
 :hints (("Goal" :in-theory (union-theories '(s260-cold-current-decode acl2::m5d-inflight acl2::tp-transaction s260-run-nth-cons
            (:e binary-+) (:e zp) eq car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-marker-step-is-the-reference-directed-store
 (b* ((tx (acl2::m5d-inflight rom s)))
  (implies (s260-ordinary-address-p addr)
    (equal (acl2::s14-word-defined addr (s260-cold-marker-step rom s marks))
       (or (acl2::s14-word-defined addr marks) (s260-writes-this-scratch-key addr tx (acl2::tp-get :age s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-canonical-key-requirements s260-transaction-destination-is-a-list s260-transaction-destination-of-current-decode
       (:instance s260-nonempty-ordinary-bank (bank (car addr))) (:instance s260-marked-probe-after-a-store (dst (nth 2 (acl2::m5d-inflight rom s)))))
     :in-theory (union-theories '(s260-cold-marker-step s260-writes-this-scratch-key acl2::s14-marks-after-instruction acl2::s14-outside-scratch
        s260-destination-address-bank-survives-resolution member-equal eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-direct-reads-of-any-unrolled-transaction
 (b* ((tx (acl2::tp-transaction dec ram rom tape)))
  (equal (s260-direct-read-addresses tx) (strip-cars (acl2::tp-args (cddar dec) (cadr dec) ram rom tape))))
 :hints (("Goal" :in-theory (union-theories '(s260-direct-read-addresses acl2::tp-transaction acl2::strip-cars-of-append
       s260-before-indexed-read-recovers-instruction-operands (:type-prescription strip-cars) acl2::list-fix-when-true-listp
       member-equal eq strip-cars endp atom (:e strip-cars) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-marked-reference-read-in-argument-list
 (implies (and (acl2::s14-ready-scratch-args args idx marks) (s260-ordinary-description (car addr))
        (member-equal addr (strip-cars (acl2::tp-args args idx ram rom tape))))
   (acl2::s14-word-defined addr marks))
 :hints (("Goal" :induct (len args)
    :in-theory (union-theories '(len acl2::s14-ready-scratch-args acl2::tp-args s260-destination-address-bank-survives-resolution
           strip-cars member-equal atom endp (:e s260-ordinary-description) (:e car) (:e cdr) (:e strip-cars) (:e member-equal)
            car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use ((:instance s260-nonempty-ordinary-bank (bank (car addr))))
      :expand ((acl2::s14-ready-scratch-args args idx marks) (acl2::tp-args args idx ram rom tape))
      :in-theory (union-theories '(s260-destination-address-bank-survives-resolution acl2::s14-outside-scratch
            strip-cars member-equal atom endp (:e s260-ordinary-description) (:e car) (:e cdr) (:e consp) (:e strip-cars)
            (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cold-ready-means-all-direct-ordinary-reads-were-marked
 (implies (and (s260-cold-service-cursor s marks) (consp (acl2::tp-get :plan s))
        (s260-ordinary-description (car addr)) (member-equal addr (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
   (acl2::s14-word-defined addr marks))
 :hints (("Goal" :use ((:instance s260-cold-ready-at-instruction (p (acl2::tp-get :plan s)) (n (nfix (acl2::tp-get :index s))))
        (:instance s260-marked-reference-read-in-argument-list (args (cddar (s260-cold-current-decode s))) (idx (cadr (s260-cold-current-decode s)))
            (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-cold-service-cursor s260-cold-current-decode acl2::m5d-inflight s260-direct-reads-of-any-unrolled-transaction) (theory 'minimal-theory)))))
(defthmd s260-starting-cold-marks-are-empty
 (not (acl2::s14-word-defined addr nil))
 :hints (("Goal" :in-theory (enable acl2::s14-word-defined acl2::tp-get))))
(defthmd s260-a-tracked-store-marks-the-key
 (iff (s260-store-at-reference-key addr pre tx age) (s260-writes-this-scratch-key addr tx age))
 :hints (("Goal" :in-theory (union-theories '(s260-store-at-reference-key iff) (theory 'minimal-theory)))))
(defun s260-marks-after-compute (pins edge rom s marks)
 (if (endp pins) marks
  (b* (((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
    (s260-marks-after-compute (cdr pins) (1+ (nfix edge)) rom model (s260-cold-marker-step rom s marks)))))
(defun s260-cold-with-state-induction (addr pins prior fixed edge rom s marks)
 (if (endp pins) (list addr prior edge s marks)
   (b* (((mv next & &) (s260-service-rise prior (car pins) fixed)) ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
     (s260-cold-with-state-induction addr (cdr pins) next fixed (1+ (nfix edge)) rom model (s260-cold-marker-step rom s marks)))))
(defthmd s260-marks-at-end-of-history-are-the-physical-store-history
 (implies (s260-ordinary-address-p addr)
   (iff (acl2::s14-word-defined addr (s260-marks-after-compute pins edge rom s marks))
        (or (s260-last-reference-directed-store addr pins prior fixed edge rom s) (acl2::s14-word-defined addr marks))))
 :hints (("Goal" :induct (s260-cold-with-state-induction addr pins prior fixed edge rom s marks)
     :in-theory (union-theories '(s260-cold-with-state-induction s260-marks-after-compute s260-last-reference-directed-store
          s260-marker-step-is-the-reference-directed-store s260-a-tracked-store-marks-the-key endp atom) (theory 'minimal-theory)))))

(defthmd s260-cold-running-edge-at-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) ((mv model & commit) (acl2::tp-cycle p edge rom s)))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
       (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s)) (s260-cold-service-cursor s marks))
     (and (s260-cold-service-cursor model (s260-cold-marker-step rom s marks))
          (equal (s260-core-pin "done" pre) (if commit 1 0)) (iff commit (not (consp (acl2::tp-get :plan model))))
          (implies (not commit) (s260-core-matches-running-model next fixed model rom)))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair s260-first-run-done-at-pair
       (:instance s260-cold-marker-advances-with-tp-cycle (rx (cadr p))) (:instance s260-serial-engine-transaction-cursor (rx (cadr p))))
    :in-theory (union-theories '(s260-core-matches-running-model (:e bitp) eql) (theory 'minimal-theory)))))
(defthmd s260-cold-physical-and-reference-prefix
 (b* ((ending (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s))
      (marks1 (s260-marks-after-compute pins edge rom s marks)))
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom) (s260-cold-service-cursor s marks)
        (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
     (and (s260-cold-service-cursor model marks1)
          (implies (consp (acl2::tp-get :plan model)) (s260-core-matches-running-model ending fixed model rom)))))
 :hints (("Goal" :induct (s260-cold-with-state-induction nil pins prior fixed edge rom s marks)
   :in-theory (union-theories '(s260-cold-with-state-induction s260-state-after-pins s260-ordinary-state-successor s260-reference-after-pins s260-marks-after-compute
          s260-model-without-cancel acl2::tp-pins-p s260-compute-segment-p endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use ((:instance s260-cold-running-edge-at-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
      (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s) (s260-marks-after-compute pins edge rom s marks)
      (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
      (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s)))
      (s260-marks-after-compute (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s)) (s260-cold-marker-step rom s marks)))
    :in-theory (union-theories '(s260-ordinary-state-successor endp atom car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-cold-inputs-preclude-an-unwritten-source-word
 (b* ((ending (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s)) (tx (acl2::m5d-inflight rom model))
      (status (s260-last-reference-directed-store addr pins prior fixed edge rom s)))
   (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom) (s260-cold-service-cursor s nil)
         (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s) (consp (acl2::tp-get :plan model))
         (s260-ordinary-description (car addr)) (member-equal addr (s260-direct-read-addresses tx)))
     (and (s260-ordinary-address-p addr) status (equal (s260-scratch-word-agrees addr ending model) (eq status :matched)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-cold-physical-and-reference-prefix (marks nil))
      (:instance s260-live-transaction-has-ordinary-key-geometry (rx 0) (prior (s260-state-after-pins pins prior fixed)) (s (s260-reference-after-pins pins edge rom s)))
      (:instance s260-cold-ready-means-all-direct-ordinary-reads-were-marked (s (s260-reference-after-pins pins edge rom s)) (marks (s260-marks-after-compute pins edge rom s nil)))
      (:instance s260-marks-at-end-of-history-are-the-physical-store-history (marks nil)) s260-starting-cold-marks-are-empty
      s260-last-observed-store-characterizes-physical-and-model-word-agreement)
    :in-theory (union-theories '(s260-apply-last-store eq (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-first-accepted-step-starts-a-cold-safe-program
 (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (eql (nth 1 (s260-nonrunning-actions (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) 1) (bitp rx)) (s260-cold-service-cursor (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))) nil))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-launch-context-from-reset
       (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
       stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
       (:instance s260-cold-suffix-on-service-launch (start 0) (count (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
    :in-theory (union-theories '(s260-cold-service-cursor s260-reference-coordinate s260-command-invariant cons-equal posp natp unicity-of-0 fix
         (:type-prescription len) (:e natp) eql car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-after-the-first-accepted-step-every-ordinary-scratch-operand-has-an-earlier-physical-store-to-the-same-word
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
     ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))
     (tx (acl2::m5d-inflight rom model)) (status (s260-last-reference-directed-store addr segment launched fixed (1+ owner) rom running)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
       (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment)
       (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model)) (s260-ordinary-description (car addr)) (member-equal addr (s260-direct-read-addresses tx)))
    (and status (s260-ordinary-address-p addr) (equal (s260-scratch-word-agrees addr ending model) (eq status :matched)))))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement s260-first-accepted-step-starts-a-cold-safe-program
       (:instance s260-cold-inputs-preclude-an-unwritten-source-word (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (fixed (s260-source-configuration))))
    :in-theory (union-theories '(eq eql) (theory 'minimal-theory)))) :rule-classes nil)

(defthmd s260-matching-argument-has-a-selected-read
 (implies (and (member-equal addr addresses) (equal (car addr) bank) (s260-ordinary-description bank))
    (s260-first-ordinary-read bank addresses))
 :hints (("Goal" :induct (len addresses) :in-theory (enable s260-first-ordinary-read s260-ordinary-description member-equal))))
(defthmd s260-ordinary-active-argument-has-the-read-bus-address
 (b* ((tx (acl2::m5d-inflight rom s)) (bank (car addr)) (a (car (s260-ordinary-address-pair bank (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
          (s260-ordinary-description bank) (member-equal addr (s260-direct-read-addresses tx)))
     (equal a (s14-flat-address addr))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction
     s260-live-transaction-has-ordinary-key-geometry (:instance s260-source-array-has-a-read-and-a-write-enable (bank (car addr)))
     (:instance s260-ordinary-bank-word-address (bank (car addr))) (:instance s260-ordinary-addresses-at-the-memory-are-the-measured-buses (bank (car addr)) (pins (list 1 rx))))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-read-output-is-the-addressed-old-word
 (b* ((tx (acl2::m5d-inflight rom s)) (bank (car addr)) ((mv & pre post) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
           (equal (acl2::tp-get :age s) 0) (s260-ordinary-description bank) (member-equal addr (s260-direct-read-addresses tx)))
    (equal (s260-ordinary-q bank post) (s260-source-word-at-key addr prior))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-live-transaction-has-ordinary-key-geometry s260-canonical-key-requirements
     s260-ordinary-active-argument-has-the-read-bus-address
     (:instance s260-matching-argument-has-a-selected-read (bank (car addr)) (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
     (:instance s260-ordinary-address-word-pair-on-running-machine (bank (car addr)))
     (:instance stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction
         (bank (car addr)) (probe (s14-flat-address addr))))
    :in-theory (union-theories '(s260-source-word-at-key) (theory 'minimal-theory)))))
(defthmd s260-ordinary-captured-data-belongs-to-the-instrumented-sample
 (implies (s260-ordinary-description bank)
   (equal (s260-ordinary-q bank (mv-nth 2 (s260-instrumented-rise prior pins fixed))) (s260-ordinary-q bank (mv-nth 2 (s260-service-rise prior pins fixed)))))
 :hints (("Goal" :use (s260-ordinary-port-group-exists-in-the-source
    (:instance s260-original-groups-on-both-edges (paths (s260-array-port-paths (car (s260-ordinary-description bank)))))
    (:instance s260-ordinary-bank-input-values (pre (mv-nth 2 (s260-instrumented-rise prior pins fixed))))
    (:instance s260-ordinary-bank-input-values (pre (mv-nth 2 (s260-service-rise prior pins fixed)))))
    :in-theory (union-theories '(cons-equal) (theory 'minimal-theory)))))
(defthmd s260-ram-word-agrees-with-transaction-read-bits
 (implies (s260-ordinary-description (car addr))
    (equal (s260-model-word-at-key addr ram) (loghead (cadr (s260-ordinary-description (car addr))) (acl2::tp-read addr ram rom tape))))
 :hints (("Goal" :use ((:instance s260-nonempty-ordinary-bank (bank (car addr))))
   :in-theory (union-theories '(s260-model-word-at-key acl2::tp-read member-equal eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-direct-ram-operands-have-the-independent-read-value
 (implies (and (member-equal pair (acl2::tp-args args idx ram rom tape)) (s260-ordinary-description (caar pair)))
   (equal (cadr pair) (acl2::tp-read (car pair) ram rom tape)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len acl2::tp-args member-equal atom endp (:e car) (:e cdr) (:e s260-ordinary-description)
    (:e member-equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-address-of-an-argument-member
 (implies (member-equal p args) (member-equal (car p) (strip-cars args)))
 :hints (("Goal" :induct (len args) :in-theory (enable strip-cars member-equal))))
(defthmd s260-ordinary-pair-is-among-the-direct-operands
 (b* ((tx (acl2::tp-transaction dec ram rom tape)))
  (implies (and (s260-ordinary-description (caar p)) (member-equal p (cadr tx)))
    (member-equal p (acl2::tp-args (cddar dec) (cadr dec) ram rom tape))))
 :hints (("Goal" :do-not-induct t :in-theory (union-theories '(acl2::tp-transaction acl2::member-of-append member-equal eq
      (:e s260-ordinary-description) (:e car) (:e cdr) (:e consp) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-pair-fields-for-ordinary-read
 (b* ((tx (acl2::m5d-inflight rom s)) (addr (car pair)))
  (implies (and (s260-ordinary-description (car addr)) (member-equal pair (cadr tx)))
     (and (member-equal addr (s260-direct-read-addresses tx))
          (equal (cadr pair) (acl2::tp-read addr (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))))
 :hints (("Goal" :use ((:instance s260-ordinary-pair-is-among-the-direct-operands (p pair) (dec (s260-cold-current-decode s))
                 (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
          (:instance s260-direct-ram-operands-have-the-independent-read-value (args (cddar (s260-cold-current-decode s))) (idx (cadr (s260-cold-current-decode s)))
                 (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
          (:instance s260-address-of-an-argument-member (p pair) (args (acl2::tp-args (cddar (s260-cold-current-decode s)) (cadr (s260-cold-current-decode s))
                 (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))))
    :in-theory (union-theories '(acl2::m5d-inflight s260-cold-current-decode s260-direct-reads-of-any-unrolled-transaction) (theory 'minimal-theory)))))
(defthmd s260-read-value-at-measured-pin-compared-with-transaction
 (b* ((tx (acl2::m5d-inflight rom s)) (addr (car pair)) (bank (car addr)) (width (cadr (s260-ordinary-description bank)))
      (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
                (equal (acl2::tp-get :age s) 0) (s260-ordinary-description bank) (member-equal pair (cadr tx)))
    (equal (equal (s260-ordinary-q bank post) (loghead width (cadr pair))) (s260-scratch-word-agrees addr prior s))))
 :hints (("Goal" :use (s260-reference-pair-fields-for-ordinary-read (:instance s260-read-output-is-the-addressed-old-word (addr (car pair)))
        (:instance s260-ram-word-agrees-with-transaction-read-bits (addr (car pair)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-ordinary-captured-data-belongs-to-the-instrumented-sample (bank (caar pair)) (pins (list 1 rx))))
     :in-theory (union-theories '(s260-scratch-word-agrees) (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-ordinary-fetch-after-first-step-returns-reference-operand-bits-exactly-when-its-latest-stored-result-matched
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
     ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)) (ending (s260-state-after-pins segment launched fixed))
     (model (s260-reference-after-pins segment (1+ owner) rom running)) (tx (acl2::m5d-inflight rom model)) (addr (car pair)) (bank (car addr))
     (width (cadr (s260-ordinary-description bank))) (status (s260-last-reference-directed-store addr segment launched fixed (1+ owner) rom running))
     (pre (mv-nth 1 (s260-service-rise ending (list 1 fetch-rx) fixed))) (post (mv-nth 2 (s260-instrumented-rise ending (list 1 fetch-rx) fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (bitp fetch-rx) (s260-compute-edge-permitted-p pre) (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
       (s260-ordinary-description bank) (member-equal pair (cadr tx)))
      (and status (equal (equal (s260-ordinary-q bank post) (loghead width (cadr pair))) (eq status :matched)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-step-establishes-actual-model-agreement s260-first-accepted-step-starts-a-cold-safe-program
       (:instance s260-cold-physical-and-reference-prefix (marks nil) (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (fixed (s260-source-configuration)))
       (:instance stories260k-rtl-after-the-first-accepted-step-every-ordinary-scratch-operand-has-an-earlier-physical-store-to-the-same-word (addr (car pair)))
       (:instance s260-reference-pair-fields-for-ordinary-read (s (s260-reference-after-pins segment (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
       (:instance s260-read-value-at-measured-pin-compared-with-transaction (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rx fetch-rx) (s (s260-reference-after-pins segment (1+ (1+ (len history))) rom (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))))))
     :in-theory (union-theories '(eq eql) (theory 'minimal-theory)))) :rule-classes nil)
