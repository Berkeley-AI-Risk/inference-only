(in-package "SV")

(include-book "source-running-scalar-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(include-book "stage-09/reference-fitted-rms-divisor/reference-fitted-rms-divisor" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-09/reference-fitted-attention-divisor/reference-fitted-attention-divisor" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-09/reference-fitted-swiglu-divisor/reference-fitted-swiglu-divisor" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s260-slow-input-shape (pc ins)
 (case (car ins)
   (:isqrt (and (member-equal pc '(5 62 93)) (equal (caddr ins) '(:den))))
   (:div (and (consp (cddr ins)) (consp (cdddr ins))
     (cond ((member-equal pc '(8 65 96)) (equal (cadddr ins) '(:den)))
           ((equal pc 52) (equal (cadddr ins) '(:sum (acl2::head acl2::i))))
           ((equal pc 82) (equal (cadddr ins) '(:a)))
           (t (and (posp (cadddr ins)) (unsigned-byte-p 64 (cadddr ins)))))))
   (otherwise t)))
(defun s260-check-slow-inputs (n)
 (if (zp n) t (and (s260-slow-input-shape (1- n) (s260-address-instruction (1- n))) (s260-check-slow-inputs (1- n)))))
(defthmd s260-checked-slow-inputs-at-site
 (implies (and (natp n) (natp pc) (< pc n) (s260-check-slow-inputs n)) (s260-slow-input-shape pc (s260-address-instruction pc)))
 :hints (("Goal" :induct (s260-check-slow-inputs n)
  :in-theory (e/d (s260-check-slow-inputs) (s260-slow-input-shape s260-address-instruction)))))
(defthmd s260-all-source-sites-have-the-checked-slow-operand-form
 (implies (and (natp pc) (< pc 104)) (s260-slow-input-shape pc (s260-address-instruction pc)))
 :hints (("Goal" :use ((:instance s260-checked-slow-inputs-at-site (n 104)))
    :in-theory (union-theories '((:e s260-check-slow-inputs) (:e natp)) (theory 'minimal-theory)))))
(defund s260-slow-request-domain (tx)
 (case (car tx)
   (:isqrt (unsigned-byte-p 45 (cadar (cadr tx))))
   (:div (let ((den (cadadr (cadr tx)))) (and (posp den) (unsigned-byte-p 64 den))))
   (otherwise t)))
(defthmd s260-simple-root-and-divider-transaction-arguments
 (implies (member-eq (car ins) '(:isqrt :div))
  (equal (cadr (acl2::tp-transaction (list ins env) ram rom tape)) (acl2::tp-args (cddr ins) env ram rom tape)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-transaction member-equal eq (:e equal) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-read-a-simple-scalar-argument
 (implies (and (not (equal bank :rom)) (equal (car args) (list bank)))
   (equal (cadar (acl2::tp-args args env ram rom tape)) (acl2::tp-read (list bank) ram rom tape)))
 :hints (("Goal" :expand ((acl2::tp-args args env ram rom tape))
    :in-theory (union-theories '(acl2::tp-address acl2::tp-indices atom eq (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-second-argument-comes-from-the-argument-tail
 (implies (consp args)
   (equal (cadadr (acl2::tp-args args env ram rom tape)) (cadar (acl2::tp-args (cdr args) env ram rom tape))))
 :hints (("Goal" :expand ((acl2::tp-args args env ram rom tape))
   :in-theory (union-theories '(atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-immediate-argument-value
 (implies (and (consp args) (integerp (car args)))
   (equal (cadar (acl2::tp-args args env ram rom tape)) (car args)))
 :hints (("Goal" :expand ((acl2::tp-args args env ram rom tape))
    :in-theory (union-theories '(acl2::tp-index atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-slow-operand-coordinate-dimensions
 (let ((dims (car (acl2::m5d-source-block pc ell pos))))
  (and (implies (member-equal pc '(5 62 93)) (equal dims nil))
       (implies (equal pc 52) (equal (car dims) 64))
       (implies (equal pc 82) (equal dims '(172)))))
 :hints (("Goal" :cases ((equal pc 5) (equal pc 62) (equal pc 93) (equal pc 52) (equal pc 82))
    :in-theory (enable acl2::m5d-source-block acl2::m5d-layout acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
       acl2::tp-position acl2::tp-layer acl2::tp-head acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block nth nthcdr take)
    :do-not-induct t)))
(defthm s260-slow-coordinate-constraints
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
    (and (natp pc) (< pc 104) (natp i) (natp j) (natp k) (natp ell) (< ell 5) (natp pos) (< pos 128)
         (implies (<= 90 pc) (equal ell 0))
         (implies (member-equal pc '(5 62 93)) (and (equal i 0) (equal j 0) (equal k 0)))
         (implies (equal pc 52) (< i 64)) (implies (equal pc 82) (and (< i 172) (equal j 0) (equal k 0)))))
 :rule-classes nil :hints (("Goal" :use (s260-slow-operand-coordinate-dimensions s260-counters-at-source-block)
    :in-theory (union-theories '(s260-valid-loop-indexes acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p natp
       (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-u45-root-and-positive-signed-denominators-fit-services
 (and (implies (and (posp x) (signed-byte-p 48 x)) (unsigned-byte-p 64 x))
      (implies (and (posp x) (signed-byte-p 40 x)) (unsigned-byte-p 64 x))
      (implies (and (posp x) (signed-byte-p 41 x)) (unsigned-byte-p 64 x)))
 :hints (("Goal" :in-theory (enable posp unsigned-byte-p signed-byte-p integer-range-p))))
(defthmd s260-rms-denominator-is-positive-and-representable
 (let* ((rom (acl2::stories260k-fixed-rom))
        (ram (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape)) (den (acl2::tp-read '(:den) ram rom tape)))
   (implies (and (member-equal pc '(8 65 96)) (natp ell) (< ell 5) (natp pos) (< pos 128) (implies (equal pc 96) (equal ell 0)))
      (and (posp den) (unsigned-byte-p 64 den))))
 :hints (("Goal" :use ((:instance acl2::m5d-original-reached-rms-divider-gets-a-strictly-positive-denominator
       (acl2::pc pc) (acl2::index index) (acl2::ell ell) (acl2::pos pos) (acl2::tape tape))
     (:instance acl2::m5d-original-rms-divider-denominator-is-the-trained-root
       (acl2::pc pc) (acl2::index index) (acl2::ell ell) (acl2::pos pos) (acl2::tape tape)))
    :in-theory (union-theories '(acl2::m5d-original-u45-radicand-root-fits-signed48 s260-u45-root-and-positive-signed-denominators-fit-services)
         (theory 'minimal-theory)))))

(defthmd s260-first-register-argument-is-a-resolved-read
 (implies (consp (car args))
   (equal (cadar (acl2::tp-args args env ram rom tape)) (acl2::tp-read (acl2::tp-address (car args) env) ram rom tape)))
 :hints (("Goal" :expand ((acl2::tp-args args env ram rom tape)) :in-theory (union-theories '(atom (:e car) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-opcode-of-any-transaction
 (equal (car (acl2::tp-transaction (list ins env) ram rom tape)) (car ins))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-transaction car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-the-score-sum-argument-selects-its-attention-head
 (implies (and (natp i) (equal (car args) '(:sum (acl2::head acl2::i))))
   (equal (cadar (acl2::tp-args args (s260-reference-index-env i j k ell pos) ram rom tape))
          (acl2::tp-read (list :sum (floor i 8)) ram rom tape)))
 :hints (("Goal" :use ((:instance s260-first-register-argument-is-a-resolved-read (env (s260-reference-index-env i j k ell pos))))
    :in-theory (e/d (s260-reference-index-env acl2::tp-get acl2::tp-address acl2::tp-index acl2::tp-indices)
       (acl2::tp-read floor acl2::tp-args)))))
(defund s260-slow-argument-requirements (pc i ram rom tape)
 (case pc
   ((5 62 93) (unsigned-byte-p 45 (acl2::tp-read '(:den) ram rom tape)))
   ((8 65 96) (let ((d (acl2::tp-read '(:den) ram rom tape))) (and (posp d) (unsigned-byte-p 64 d))))
   (52 (let ((d (acl2::tp-read (list :sum (floor i 8)) ram rom tape))) (and (posp d) (unsigned-byte-p 64 d))))
   (82 (let ((d (acl2::tp-read '(:a) ram rom tape))) (and (posp d) (unsigned-byte-p 64 d))))
   (otherwise t)))
(defthmd s260-source-slow-transaction-uses-the-selected-argument
 (b* ((env (s260-reference-index-env i j k ell pos)) (tx (acl2::tp-transaction (list ins env) ram rom tape)))
  (implies (and (natp i) (s260-slow-input-shape pc ins) (s260-slow-argument-requirements pc i ram rom tape))
      (s260-slow-request-domain tx)))
 :hints (("Goal" :cases ((equal (car ins) :div) (equal (car ins) :isqrt))
  :do-not '(preprocess) :use ( (:instance s260-simple-root-and-divider-transaction-arguments (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-read-a-simple-scalar-argument (args (cddr ins)) (bank :den) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-second-argument-comes-from-the-argument-tail (args (cddr ins)) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-read-a-simple-scalar-argument (args (cdddr ins)) (bank :den) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-read-a-simple-scalar-argument (args (cdddr ins)) (bank :a) (env (s260-reference-index-env i j k ell pos)))
    (:instance s260-the-score-sum-argument-selects-its-attention-head (args (cdddr ins)))
    (:instance s260-immediate-argument-value (args (cdddr ins)) (env (s260-reference-index-env i j k ell pos))))
   :in-theory (union-theories '(s260-slow-request-domain s260-slow-input-shape s260-slow-argument-requirements s260-opcode-of-any-transaction
    member-equal eq eql posp (:e equal) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-trained-prefix-ram (pc i j k ell pos tape)
 (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k) ell pos (acl2::stories260k-fixed-rom) tape))
(defthmd s260-normalization-root-is-in-range-at-all-three-sites
 (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit) (member-equal pc '(5 62 93)))
  (unsigned-byte-p 45 (acl2::tp-read '(:den) (s260-trained-prefix-ram pc i j k ell pos tape) (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-slow-coordinate-constraints
   (:instance acl2::m5d-original-reached-radicand-is-u45-at-every-fitted-root-clock (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::tape tape)))
   :in-theory (union-theories '(s260-trained-prefix-ram (:e <)) (theory 'minimal-theory)))))
(encapsulate ()
 (local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))
(defthmd s260-attention-head-in-range-for-a-coordinate
 (implies (and (natp i) (< i 64)) (and (natp (floor i 8)) (< (floor i 8) 8)))
 :hints (("Goal" :in-theory (disable floor)))))
(defthmd s260-attention-divisor-is-positive-and-representable
 (b* ((d (acl2::tp-read (list :sum (floor i 8)) (s260-trained-prefix-ram 52 i j k ell pos tape) (acl2::stories260k-fixed-rom) tape)))
  (implies (acl2::m5d-live-coordinate-p 52 age i j k ell pos limit) (and (posp d) (unsigned-byte-p 64 d))))
 :hints (("Goal" :use ((:instance s260-slow-coordinate-constraints (pc 52)) s260-attention-head-in-range-for-a-coordinate
   (:instance acl2::m5d-original-reached-attention-divider-gets-a-strictly-positive-denominator (acl2::ell ell) (acl2::pos pos) (acl2::h (floor i 8)) (acl2::tape tape)
          (acl2::index (acl2::m5d-pc-index 52 ell pos i j k))))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-u45-root-and-positive-signed-denominators-fit-services (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-swiglu-divisor-is-positive-and-representable
 (b* ((d (acl2::tp-read '(:a) (s260-trained-prefix-ram 82 i j k ell pos tape) (acl2::stories260k-fixed-rom) tape)))
  (implies (acl2::m5d-live-coordinate-p 82 age i j k ell pos limit) (and (posp d) (unsigned-byte-p 64 d))))
 :hints (("Goal" :use ((:instance s260-slow-coordinate-constraints (pc 82))
   (:instance acl2::m5d-original-reached-swiglu-divider-gets-a-strictly-positive-denominator (acl2::ell ell) (acl2::pos pos) (acl2::i i) (acl2::tape tape)))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-u45-root-and-positive-signed-denominators-fit-services (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-numerical-prefix-satisfies-every-variable-slow-argument
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
   (s260-slow-argument-requirements pc i (s260-trained-prefix-ram pc i j k ell pos tape) (acl2::stories260k-fixed-rom) tape))
 :hints (("Goal" :cases ((equal pc 52) (equal pc 82) (member-equal pc '(5 62 93)) (member-equal pc '(8 65 96)))
     :do-not '(preprocess) :use (s260-slow-coordinate-constraints s260-normalization-root-is-in-range-at-all-three-sites
       s260-attention-divisor-is-positive-and-representable s260-swiglu-divisor-is-positive-and-representable
       (:instance s260-rms-denominator-is-positive-and-representable (index (acl2::m5d-pc-index pc ell pos i j k))))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-slow-argument-requirements member-equal eql eq (:e <) (:e car) (:e cdr) (:e consp)
         (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-slow-argument-range-at-any-trained-site
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (s260-slow-request-domain (s260-model-transaction-at-source-site pc i j k ell pos (s260-trained-prefix-ram pc i j k ell pos tape) (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use (s260-slow-coordinate-constraints s260-all-source-sites-have-the-checked-slow-operand-form
     s260-numerical-prefix-satisfies-every-variable-slow-argument
     (:instance s260-source-slow-transaction-uses-the-selected-argument (ins (s260-address-instruction pc)) (ram (s260-trained-prefix-ram pc i j k ell pos tape)) (rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(s260-model-transaction-at-source-site) (theory 'minimal-theory)))))
(defthmd s260-original-pin-prefix-slow-transaction-uses-safe-operands
 (b* ((rom (s260-trained-tensors)) (ref (s260-reference-after-pins pins edge rom (acl2::tp-reset))))
  (implies (and (s14-progress-domain q) (equal (acl2::m5d-reference-cursor ref) (acl2::m5d-logical-cursor q))
                (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 q))))
     (s260-slow-request-domain (acl2::m5d-inflight rom ref))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-canonical-logical-cursor-in-a-running-state s260-source-legal-registers-identify-live-coordinates
    (:instance acl2::m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix (acl2::history pins) (acl2::edge edge) (acl2::rom (s260-trained-tensors)) (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)))
    (:instance s260-loop-block-and-source-code-select-identical-transactions (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))
       (rom (s260-trained-tensors)) (tape (acl2::tp-get :tape (s260-reference-after-pins pins edge (s260-trained-tensors) (acl2::tp-reset))))
       (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)
            (acl2::tp-get :tape (s260-reference-after-pins pins edge (s260-trained-tensors) (acl2::tp-reset))))))
    (:instance s260-slow-argument-range-at-any-trained-site (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)) (tape (acl2::tp-get :tape (s260-reference-after-pins pins edge (s260-trained-tensors) (acl2::tp-reset))))))
   :in-theory (union-theories '(s260-trained-prefix-ram s260-trained-tensors-are-the-original-trained-rom s260-reference-shadow-runs-the-same-pin-history) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-running-square-root-argument-fits-45-bits-and-every-reference-divisor-is-positive-and-fits-64-bits
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
    (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
    ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
    (model (s260-reference-after-pins segment (1+ owner) rom running)) (tx (acl2::m5d-inflight rom model)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
    (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model)))
    (and (implies (eq (car tx) :isqrt) (unsigned-byte-p 45 (cadar (cadr tx))))
         (implies (eq (car tx) :div) (and (posp (cadadr (cadr tx))) (unsigned-byte-p 64 (cadadr (cadr tx))))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
    (:instance s260-last-position-agrees-at-first-launch (rom (s260-trained-tensors))) (:instance s260-tape-extent-through-any-running-prefix (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
    (:instance s260-original-pin-prefix-slow-transaction-uses-safe-operands (pins (append history (cons (list 1 rx) segment))) (edge 1) (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
   :in-theory (union-theories '(s260-slow-request-domain s260-reference-after-the-launch-and-running-segment s260-last-position-agrees-with-tape s260-core-matches-running-model eql eq)
    (theory 'minimal-theory)))) :rule-classes nil)
