; Check the activation RAM and trained gain ROM on the same four-clock normalization history, starting with defined scalar state at row entry.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midram-enabled (age)
 (if (equal age 0) (m5d-vg-all (list (ts-gm-clock (ts-midnorm-sites t) 0) (ts-head-clock-sized 6 (ts-gain-row))))
    (ts-gm-clock (ts-midnorm-sites t) age)))
(defun ts-midram-physical-control (age address actual)
 (ts-qd-selected (ts-midram-enabled age)
   (if address (if actual (ts-x-base) (ts-x-address)) (if actual (ts-x-enable) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-midram-physical-control 0 t t) (ts-midram-physical-control 0 t nil) ts-midram-the-read-bit-address-is-the-normalization-row-times-sixteen)
(ts-factor-compare (ts-midram-physical-control 0 nil t) (ts-midram-physical-control 0 nil nil) ts-midram-the-row-entry-asserts-memory-read)
(ts-factor-compare (ts-midram-physical-control 1 nil t) (ts-midram-physical-control 1 nil nil) ts-midram-the-next-clock-clears-memory-read)

; Interpret the structural read as a word-valued operation.
(local (defthmd ts-midram-six-bit-limit-is-identity
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-midram-the-sized-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-midram-six-bit-limit-is-identity ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midram-physical-read-control
 (implies (and (equal (svex-eval (ts-midram-enabled 0) env) 1) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)))
    (and (equal (svex-eval (ts-x-enable) env) 1) (equal (svex-eval (ts-x-base) env) (* 16 (svex-eval (ts-gain-row) env)))))
 :hints (("Goal" :use (ts-midram-the-read-bit-address-is-the-normalization-row-times-sixteen ts-midram-the-row-entry-asserts-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 0)) (rhs (ts-x-address)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 0)) (rhs (ts-x-base)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 0)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 0)) (rhs 1)))
   :in-theory (union-theories '(ts-midram-physical-control ts-qd-selected ts-midram-the-sized-row-offset ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midram-physical-hold-control
 (implies (equal (svex-eval (ts-midram-enabled 1) env) 1) (equal (svex-eval (ts-x-enable) env) 0))
 :hints (("Goal" :use (ts-midram-the-next-clock-clears-memory-read
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 1)) (rhs (ts-x-enable)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-enabled 1)) (rhs 0)))
   :in-theory (union-theories '(ts-midram-physical-control ts-qd-selected ts-row-eval-of-integer (:e integerp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midram-a-qualified-bank-read-loads-the-actual-addressed-activation
 (let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (equal (svex-eval (ts-midram-enabled 0) env) 1))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env)))))
 :hints (("Goal" :use (ts-midram-physical-read-control ts-x-sixteen-output-bits-come-from-the-physical-read-lanes
      (:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env)))
      (:instance ts-head-activation-read-ignores-padding-at-a-valid-column (col (svex-eval (ts-gain-row) env)) (word (svex-eval (ts-x-storage nil) env)))
      (:instance ts-row-read-lanes-form-selected-slice (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable)) (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-framed ts-row-eval-constant-width-concat ts-row-eval-of-integer svex-eval-of-quoted
             (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp (:e bitp) (:e unsigned-byte-p) fix acl2::unicity-of-0 acl2::commutativity-of-+  (:e integerp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midram-a-qualified-hold-retains-all-sixteen-read-bits
 (implies (equal (svex-eval (ts-midram-enabled 1) env) 1) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env)))
 :hints (("Goal" :use (ts-x-sixteen-output-bits-come-from-the-physical-read-lanes ts-midram-physical-hold-control
    (:instance ts-head-activation-disabled-lanes-hold-without-address (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable))
           (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '(ts-x-lanes ts-x-out ts-launch-word ts-x-qreg s14-public-limit-term ts-row-eval-constant-width-concat
        ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen (:e natp) (:e integerp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midram-storage-is-the-physical-state-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midram-read-output-follows-one-physical-clock
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-x-out nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-x-out t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock
     (name '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync")) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-x-out ts-launch-word
       s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
       svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp)
       mv-nth car-cons cdr-cons (:e natp) (:e integerp) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix)
       (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-midram-two-physical-clocks-deliver-the-addressed-ram-cell
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q)
       (unsigned-byte-p 6 (svex-eval (ts-gain-row) read))
       (equal (svex-eval (ts-midram-enabled 0) read) 1)
       (equal (svex-eval (ts-midram-enabled 1) hold) 1))
     (equal (svex-eval (ts-factor-x) issue) (ts-x-word (svex-eval (ts-gain-row) read) prior))))
 :hints (("Goal" :use (ts-midram-read-output-follows-one-physical-clock
   (:instance ts-midram-read-output-follows-one-physical-clock (p q) (q r) (prior (ts-row-state-after prior p)))
   (:instance ts-midram-a-qualified-bank-read-loads-the-actual-addressed-activation (env (ts-qn-env p prior)))
   (:instance ts-midram-a-qualified-hold-retains-all-sixteen-read-bits (env (ts-factor-rising-env p q prior))))
   :in-theory (union-theories '(ts-x-word ts-midram-storage-is-the-physical-state-binding ts-factor-rising-env
      ts-factor-x ts-x-out (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midram-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-midram-coordinate-enables-read-and-hold
 (implies (ts-layer-gain-fetch-p pc ell row read hold prior)
   (and (equal (svex-eval (ts-midram-enabled 0) (ts-qn-env read prior)) 1)
        (equal (svex-eval (ts-midram-enabled 1) (ts-factor-rising-env read hold prior)) 1)))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-midnorm-sites t)) (age 0) (env (ts-qn-env read prior)))
       (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-midnorm-sites t)) (age 1) (env (ts-factor-rising-env read hold prior))))
  :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p ts-midram-enabled ts-midnorm-sites member-equal
      ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-midram-eval-bitand ts-row-eval-of-integer
      (:e integer-listp) (:e integerp) (:e natp) (:e equal) (:e 4vec-bitand) endp car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midram-the-same-two-read-clocks-bring-the-addressed-activation-and-trained-coefficient-to-issue
 (let ((issue (ts-factor-rising-env hold q (ts-row-state-after prior read))))
  (implies (ts-layer-gain-fetch-p pc ell row read hold prior)
    (and (equal (svex-eval (ts-factor-x) issue) (ts-x-word row prior))
      (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
      (equal (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
          (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (ts-layer-gain-two-fitted-clocks-deliver-the-trained-attention-or-feed-forward-normalization-coefficient
      ts-midram-coordinate-enables-read-and-hold
      (:instance ts-midram-two-physical-clocks-deliver-the-addressed-ram-cell (p read) (q hold) (r q)))
   :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midram-the-fitted-product-uses-the-original-row-in-activation-ram-and-the-fixed-layer-gain
 (let* ((start (ts-row-state-after (ts-row-state-after prior read) hold)) (env (ts-qn-env issue start))
        (next (ts-factor-rising-env issue multiply start)) (x (ts-x-word row prior))
        (gain (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next)
     (unsigned-byte-p 16 x) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 16 x) gain)))))
 :hints (("Goal" :use ((:instance ts-midram-the-same-two-read-clocks-bring-the-addressed-activation-and-trained-coefficient-to-issue (q issue))
       ts-midnorm-a-trained-layer-gain-and-the-signed-activation-produce-the-physical-product)
     :in-theory (union-theories '(ts-factor-rising-env ts-layer-gain-fetch-p ts-layer-gain-coordinate-p) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-midram-the-attention-and-feed-forward-products-use-the-reference-activation-and-trained-gain
 (let* ((start (ts-row-state-after (ts-row-state-after prior read) hold)) (env (ts-qn-env issue start))
        (next (ts-factor-rising-env issue multiply start)) (rom (acl2::stories260k-fixed-rom)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next)
           (loghead 64 (* (acl2::tp-read (list :x row) ram rom tape)
                          (acl2::tp-read (ts-layer-gain-address pc ell row) ram rom tape))))))
 :hints (("Goal" :use (ts-midram-the-fitted-product-uses-the-original-row-in-activation-ram-and-the-fixed-layer-gain
     (:instance ts-ref-x-ram-agrees-p-necc (probe row))) :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defconst *ts-midram-scalar-hold-sites* '(5 6 7 62 63 64 93 94 95))
(defun ts-midram-scalar-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-midram-scalar-hold-sites*) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
   (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0)
   (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-midram-scalar-transfer (actual)
 (ts-qd-selected (ts-midram-scalar-guard) (ts-rms-ss t actual)))
(ts-factor-compare (ts-midram-scalar-transfer t) (ts-midram-scalar-transfer nil) ts-midram-the-root-gain-and-scaling-clocks-hold-the-scalar)


(local (defthmd ts-midram-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-midram-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-midram-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-midram-known-equality ts-midram-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-midram-scalar-guard-is-active
 (implies (and (member-equal pc *ts-midram-scalar-hold-sites*) (ts-factor-clock-p pc age env)
               (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-midram-scalar-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-midram-scalar-guard ts-midram-sites-equality ts-factor-clock-p
      ts-midram-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-midram-eval-bitand
      ts-row-eval-of-integer (:e natp) (:e integer-listp) (:e integerp) (:e 4vec-bitand) (:e equal) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midram-the-physical-scalar-latch-is-held-on-every-live-root-gain-and-scale-clock
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-midram-scalar-hold-sites*) (ts-qn-bits-p p) (ts-factor-clock-p pc age env)
          (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-rms-ss t nil) next) (svex-eval (ts-rms-ss t nil) env))))
 :hints (("Goal" :use ((:instance ts-midram-scalar-guard-is-active (env (ts-qn-env p prior)))
     (:instance ts-midram-the-root-gain-and-scaling-clocks-hold-the-scalar (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-scalar-guard)) (rhs (ts-rms-ss t nil)) (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midram-scalar-guard)) (rhs (ts-rms-ss t t)) (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-midram-scalar-transfer ts-qd-selected ts-rms-ss ts-rad-a-physical-state-word-follows-one-clock
      (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midram-gain-pcs-hold-the-scalar
 (implies (member-equal pc '(6 63)) (member-equal pc *ts-midram-scalar-hold-sites*))
 :hints (("Goal" :in-theory (enable member-equal)))))
(defthmd ts-midram-from-the-row-entry-both-read-clocks-and-both-multiplier-clocks-compute-the-reference-product
 (let* ((first (ts-qn-env read prior)) (start (ts-row-state-after (ts-row-state-after prior read) hold))
        (env (ts-qn-env issue start)) (next (ts-factor-rising-env issue multiply start)) (rom (acl2::stories260k-fixed-rom)))
  (implies (and (ts-ref-x-ram-agrees-p prior ram tape) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) first)))
    (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (acl2::tp-read (list :x row) ram rom tape) (acl2::tp-read (ts-layer-gain-address pc ell row) ram rom tape))))))
 :hints (("Goal" :use (ts-midram-the-attention-and-feed-forward-products-use-the-reference-activation-and-trained-gain
    ts-midram-gain-pcs-hold-the-scalar
    (:instance ts-midram-the-physical-scalar-latch-is-held-on-every-live-root-gain-and-scale-clock (age 0) (p read) (q hold))
    (:instance ts-midram-the-physical-scalar-latch-is-held-on-every-live-root-gain-and-scale-clock (age 1) (p hold) (q issue) (prior (ts-row-state-after prior read))))
   :in-theory (union-theories '(ts-factor-rising-env ts-layer-gain-fetch-p ts-layer-gain-coordinate-p) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
