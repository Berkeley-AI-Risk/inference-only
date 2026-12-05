; Trace both transformer residual additions through the two RAM reads and signed arithmetic to the trained program.
(in-package "SV")
(include-book "fitted-residual-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "residual-rows" :dir :fit14-health :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Both out RAM banks supply one signed 40-bit projected coordinate.
(defun ts-add-out-path (high name) (list* "core" (if high "out_mem_out_mem_0_1_s" "out_mem_out_mem_0_0_s") name))
(defun ts-add-out (next)
 (svex-call 'concat (list 32 (ts-launch-word 32 (ts-add-out-path nil "bp_reg_sync") next)
                              (ts-launch-word 8 (ts-add-out-path t "bp_reg_sync") next))))
(defun ts-add-simple (next) (ts-launch-word 64 '("core" . "simple_value") next))
(defun ts-add-sum ()
 (s14-public-limit-term 64 (svex-call '+ (list (svex-call 'signx (list 16 (ts-x-out nil)))
                                              (svex-call 'signx (list 40 (ts-add-out nil)))))))
(defun ts-add-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age)
       (if (equal age 2) (ts-product-clock-guard-defined '(16 40) (list (ts-x-out nil) (ts-add-out nil)))
                         (ts-head-clock-sized 64 (ts-add-simple nil))))))

(defun ts-add-reg (path next)
 (if next (ts-row-fitted-state-form path) (svex-var (s14-public-register-key path))))
(defun ts-add-q (high next) (ts-add-reg (ts-add-out-path high "bp_reg_sync") next))
(defun ts-add-bank (high) (ts-add-reg (ts-add-out-path high "ram_MEM") nil))
(defun ts-add-first-lane (high)
 (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-add-q high t))))
(defun ts-add-read-enable (high) (ts-head-activation-argument 0 (ts-add-first-lane high)))
(defun ts-add-read-base (high)
 (ts-head-activation-argument 0 (ts-head-activation-argument 1 (ts-add-first-lane high))))
(defun ts-add-framed (high) (svex-call 'concat (list 16384 (ts-add-bank high) (4vec-x))))
(defun ts-add-lanes (high)
 (ts-row-read-lanes 32 0 (ts-add-read-base high) (ts-add-read-enable high) (ts-add-framed high) (ts-add-q high nil)))
(defun ts-add-plane-next (high) (svex-call 'concat (list 32 (ts-add-lanes high) 0)))
(defthmd ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
 (implies (booleanp high) (equal (svex-eval (ts-add-q high t) env) (svex-eval (ts-add-plane-next high) env)))
 :hints (("Goal" :cases (high)
   :use ((:instance svex-rewrite-top-correct (x (ts-add-q high t))) (:instance svex-rewrite-top-correct (x (ts-add-plane-next high))))
   :in-theory (union-theories '(booleanp (:e ts-add-q) (:e ts-add-plane-next) (:e svex-rewrite-top) (:e equal))
                                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-add-read-guard (age)
 (m5d-vg-all (list (ts-gm-clock '(57 88) age) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-add-base32 () (svex-call 'concat (list 5 0 (s14-public-limit-term 6 (ts-gain-row)))))
(defun ts-add-port (bank age address actual)
 (ts-qd-selected (ts-add-read-guard age)
   (if address (if actual (if (eq bank :x) (ts-x-base) (ts-add-read-base bank))
                     (if (eq bank :x) (ts-x-address) (ts-add-base32)))
       (if actual (if (eq bank :x) (ts-x-enable) (ts-add-read-enable bank)) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-add-port :x 0 t t) (ts-add-port :x 0 t nil) ts-add-bank-x-address)
(ts-factor-compare (ts-add-port :x 0 nil t) (ts-add-port :x 0 nil nil) ts-add-bank-x-read)
(ts-factor-compare (ts-add-port :x 1 nil t) (ts-add-port :x 1 nil nil) ts-add-bank-x-hold)
(ts-factor-compare (ts-add-port nil 0 t t) (ts-add-port nil 0 t nil) ts-add-bank-low-address)
(ts-factor-compare (ts-add-port nil 0 nil t) (ts-add-port nil 0 nil nil) ts-add-bank-low-read)
(ts-factor-compare (ts-add-port nil 1 nil t) (ts-add-port nil 1 nil nil) ts-add-bank-low-hold)
(ts-factor-compare (ts-add-port t 0 t t) (ts-add-port t 0 t nil) ts-add-bank-high-address)
(ts-factor-compare (ts-add-port t 0 nil t) (ts-add-port t 0 nil nil) ts-add-bank-high-read)
(ts-factor-compare (ts-add-port t 1 nil t) (ts-add-port t 1 nil nil) ts-add-bank-high-hold)

(defun ts-ap-extra (pc age)
 (if (and (equal pc 57) (equal age 2)) (ts-head-clock-sized 48 (ts-rms-ss t nil)) 1))
(defun ts-ap-guard (pc age)
 (m5d-vg-all (list (ts-ap-extra pc age) (ts-add-guard pc age))))
(defun ts-ap-output (age actual)
 (if actual (if (equal age 7) (ts-norm-a "a_q" t) (ts-add-simple t))
       (if (equal age 2) (ts-add-sum) (ts-add-simple nil))))
(defun ts-ap-qualified (pc age actual) (ts-qd-selected (ts-ap-guard pc age) (ts-ap-output age actual)))
(ts-factor-compare (ts-ap-qualified 57 2 t) (ts-ap-qualified 57 2 nil) ts-ap-route-57-2)
(ts-factor-compare (ts-ap-qualified 57 3 t) (ts-ap-qualified 57 3 nil) ts-ap-route-57-3)
(ts-factor-compare (ts-ap-qualified 57 4 t) (ts-ap-qualified 57 4 nil) ts-ap-route-57-4)
(ts-factor-compare (ts-ap-qualified 57 5 t) (ts-ap-qualified 57 5 nil) ts-ap-route-57-5)
(ts-factor-compare (ts-ap-qualified 57 6 t) (ts-ap-qualified 57 6 nil) ts-ap-route-57-6)
(ts-factor-compare (ts-ap-qualified 57 7 t) (ts-ap-qualified 57 7 nil) ts-ap-route-57-7)
(ts-factor-compare (ts-ap-qualified 88 2 t) (ts-ap-qualified 88 2 nil) ts-ap-route-88-2)
(ts-factor-compare (ts-ap-qualified 88 3 t) (ts-ap-qualified 88 3 nil) ts-ap-route-88-3)
(ts-factor-compare (ts-ap-qualified 88 4 t) (ts-ap-qualified 88 4 nil) ts-ap-route-88-4)
(ts-factor-compare (ts-ap-qualified 88 5 t) (ts-ap-qualified 88 5 nil) ts-ap-route-88-5)
(ts-factor-compare (ts-ap-qualified 88 6 t) (ts-ap-qualified 88 6 nil) ts-ap-route-88-6)
(ts-factor-compare (ts-ap-qualified 88 7 t) (ts-ap-qualified 88 7 nil) ts-ap-route-88-7)

(local (defthmd ts-addr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-addr-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-addr-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-addr-known-equality ts-addr-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-addr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-addr-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-addr-known-equality m5d-vg-all ts-addr-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-addr-six-bit-limit
 (implies (unsigned-byte-p 6 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 6 form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-addr-row-offset
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-x-address) env) (* 16 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :use ((:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env))))
    :in-theory (union-theories '(ts-x-address ts-row-eval-constant-width-concat ts-addr-six-bit-limit ts-row-eval-of-integer
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-addr-width
 (implies (unsigned-byte-p 6 row) (unsigned-byte-p 9 row)) :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-addr-base32
 (implies (unsigned-byte-p 6 (svex-eval (ts-gain-row) env)) (equal (svex-eval (ts-add-base32) env) (* 32 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-add-base32 ts-row-eval-constant-width-concat ts-addr-six-bit-limit
    ts-addr-width ts-sampler-row-base-numerical-value ts-row-eval-of-integer (:e integerp) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-addr-clock-p (pc age row env)
 (and (member-equal pc '(57 88)) (ts-factor-clock-p pc age env) (unsigned-byte-p 6 row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-addr-read-guard-is-one
 (implies (and (member-equal age '(0 1)) (ts-addr-clock-p pc age row env)) (equal (svex-eval (ts-add-read-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-addr-clock-p ts-add-read-guard ts-gm-clock ts-factor-clock-p ts-addr-sites-equality
    ts-addr-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-addr-eval-bitand
    ts-row-eval-of-integer member-equal endp (:e integer-listp) (:e integerp) (:e natp) (:e 4vec-bitand)
    car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-addr-both-ports-at-read-or-hold
 (implies (and (member-equal bank '(:x nil t)) (member-equal age '(0 1)) (implies address (equal age 0)) (booleanp address))
   (equal (svex-eval (ts-add-port bank age address t) env) (svex-eval (ts-add-port bank age address nil) env)))
 :hints (("Goal" :use (ts-add-bank-x-address ts-add-bank-x-read ts-add-bank-x-hold ts-add-bank-low-address ts-add-bank-low-read ts-add-bank-low-hold ts-add-bank-high-address ts-add-bank-high-read ts-add-bank-high-hold)
  :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it
 (implies (and (ts-addr-clock-p pc age row env) (member-equal age '(0 1)) (member-equal bank '(:x nil t)))
   (and (equal (svex-eval (if (eq bank :x) (ts-x-enable) (ts-add-read-enable bank)) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (if (eq bank :x) (ts-x-base) (ts-add-read-base bank)) env) (* (if (eq bank :x) 16 32) row)))))
 :hints (("Goal" :use (ts-addr-read-guard-is-one (:instance ts-addr-both-ports-at-read-or-hold (address nil))
       (:instance ts-addr-both-ports-at-read-or-hold (address t))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-x-enable)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-add-read-enable bank)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-x-base)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-add-read-base bank)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-x-address)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs (ts-add-base32)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-add-read-guard age)) (rhs 0)))
   :cases ((eq bank :x) (equal age 0))
   :in-theory (union-theories '(ts-addr-clock-p ts-add-port ts-qd-selected ts-addr-row-offset ts-addr-base32
      ts-row-eval-of-integer (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-addr-x-read
 (let ((col (svex-eval (ts-gain-row) env)))
 (implies (and (unsigned-byte-p 6 col) (ts-addr-clock-p pc 0 col env))
    (equal (svex-eval (ts-x-out t) env) (4vec-part-select (* 16 col) 16 (svex-eval (ts-x-storage nil) env)))))
 :hints (("Goal" :use ((:instance ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it (age 0) (row (svex-eval (ts-gain-row) env)) (bank :x)) ts-x-sixteen-output-bits-come-from-the-physical-read-lanes
      (:instance ts-head-activation-concat-of-low-six-is-16-times-column (col (svex-eval (ts-gain-row) env)))
      (:instance ts-head-activation-read-ignores-padding-at-a-valid-column (col (svex-eval (ts-gain-row) env)) (word (svex-eval (ts-x-storage nil) env)))
      (:instance ts-row-read-lanes-form-selected-slice (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable)) (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '((:e member-equal) (:e equal) ts-x-lanes ts-x-framed ts-row-eval-constant-width-concat ts-row-eval-of-integer svex-eval-of-quoted
             (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp (:e bitp) (:e unsigned-byte-p) fix acl2::unicity-of-0 acl2::commutativity-of-+  (:e integerp) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-addr-x-hold
 (implies (ts-addr-clock-p pc 1 row env) (equal (svex-eval (ts-x-out t) env) (svex-eval (ts-x-out nil) env)))
 :hints (("Goal" :use (ts-x-sixteen-output-bits-come-from-the-physical-read-lanes (:instance ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it (age 1) (bank :x))
    (:instance ts-head-activation-disabled-lanes-hold-without-address (n 16) (bit 0) (base (ts-x-base)) (en (ts-x-enable))
           (raw (ts-x-framed)) (q (ts-x-qreg nil))))
   :in-theory (union-theories '((:e member-equal) (:e equal) ts-x-lanes ts-x-out ts-launch-word ts-x-qreg s14-public-limit-term ts-row-eval-constant-width-concat
        ts-row-eval-of-integer ts-head-activation-concat-zero-cuts-low-sixteen (:e natp) (:e integerp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-addr-a-qualified-read-loads-the-addressed-projection-plane
 (implies (and (booleanp high) (ts-addr-clock-p pc 0 row env))
  (equal (svex-eval (ts-add-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-add-bank high) env))))
 :hints (("Goal" :use (ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it (age 0) (bank high))
       (:instance ts-row-word-ignores-upper-end-of-physical-plane (word (svex-eval (ts-add-bank high) env)))
       ts-addr-width ts-row-base-is-an-eligible-read-address
       (:instance ts-row-read-lanes-form-selected-slice (n 32) (bit 0) (base (ts-add-read-base high)) (en (ts-add-read-enable high))
                  (raw (ts-add-framed high)) (q (ts-add-q high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-addr-clock-p booleanp ts-add-plane-next ts-add-lanes ts-add-framed ts-row-eval-constant-width-concat
       ts-row-eval-of-integer svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp fix
       acl2::unicity-of-0 acl2::commutativity-of-+ (:e integerp) (:e natp) (:e binary-+) (:e bitp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-addr-low-plane-hold
 (equal (4vec-concat 32 (4vec-part-select 0 32 word) 0) (4vec-concat 32 word 0))))
(defthmd ts-addr-a-qualified-hold-keeps-the-projection-output
 (implies (and (booleanp high) (ts-addr-clock-p pc 1 row env))
   (equal (svex-eval (ts-add-q high t) env) (4vec-concat 32 (svex-eval (ts-add-q high nil) env) 0)))
 :hints (("Goal" :use (ts-add-both-projection-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-addr-both-residual-adds-read-the-current-x-and-projection-row-and-hold-it (age 1) (bank high))
       (:instance ts-head-activation-disabled-lanes-hold-without-address (n 32) (bit 0) (base (ts-add-read-base high))
           (en (ts-add-read-enable high)) (raw (ts-add-framed high)) (q (ts-add-q high nil))))
    :cases (high)
    :in-theory (union-theories '(booleanp ts-add-plane-next ts-add-lanes ts-row-eval-constant-width-concat ts-row-eval-of-integer
         (:e integerp) (:e natp) (:e member-equal) (:e equal) ts-addr-low-plane-hold)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-addr-x-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-addr-x-rising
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

(local (defthmd ts-addr-projection-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-add-bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp ts-add-bank ts-add-reg ts-add-out-path
    ts-qn-env ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
    svex-env-lookup-of-append svar-fix-when-svar-p (:e ts-machine-tables) (:e s14-public-register-key)
    (:e svex-env-boundp) (:e svar-fix) (:e svar-p) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-addr-projection-read-register-follows-the-clock
 (implies (and (booleanp high) (ts-qn-bits-p p))
   (equal (svex-eval (ts-add-q high nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-add-q high t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (high) :use ((:instance ts-row-state-form-denotes-actual-observed-clock
     (name (ts-add-out-path high "bp_reg_sync")) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(booleanp ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-add-q ts-add-reg ts-add-out-path
       ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
       svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp)
       mv-nth car-cons cdr-cons (:e natp) (:e integerp) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix)
       (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-addr-plane-word (high row prior)
 (4vec-part-select (* 32 row) 32 (svex-env-lookup (s14-public-register-key (ts-add-out-path high "ram_MEM")) prior)))
(local (defthmd ts-addr-two-physical-clocks-deliver-the-original-cells
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
       (ts-addr-clock-p pc 0 row read) (ts-addr-clock-p pc 1 row hold))
    (and (equal (svex-eval (ts-x-out nil) issue) (ts-x-word row prior))
         (equal (svex-eval (ts-add-q high nil) issue) (4vec-concat 32 (ts-addr-plane-word high row prior) 0)))))
 :hints (("Goal" :use (ts-addr-x-rising (:instance ts-addr-x-rising (p q) (q r) (prior (ts-row-state-after prior p)))
       ts-addr-projection-read-register-follows-the-clock
       (:instance ts-addr-projection-read-register-follows-the-clock (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-addr-x-read (env (ts-qn-env p prior)))
       (:instance ts-addr-x-hold (env (ts-factor-rising-env p q prior)))
       (:instance ts-addr-a-qualified-read-loads-the-addressed-projection-plane (env (ts-qn-env p prior)))
       (:instance ts-addr-a-qualified-hold-keeps-the-projection-output (env (ts-factor-rising-env p q prior))))
    :in-theory (union-theories '(ts-addr-clock-p ts-x-word ts-addr-plane-word ts-addr-x-binding ts-addr-projection-ram-binding ts-factor-rising-env)
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-addr-pack (low high) (4vec-concat 32 (4vec-concat 32 low 0) (4vec-concat 8 high 0)))
(defun ts-addr-projection-word (row prior) (ts-addr-pack (ts-addr-plane-word nil row prior) (ts-addr-plane-word t row prior)))
(local (fgl::def-fgl-thm ts-addr-pack-ignores-upper-framing
 (equal (ts-addr-pack (4vec-concat 32 low 0) (4vec-concat 32 high 0)) (ts-addr-pack low high))))
(local (defthmd ts-addr-pack-is-the-joined-operand
 (equal (svex-eval (ts-add-out next) env) (ts-addr-pack (svex-eval (ts-add-q nil next) env) (svex-eval (ts-add-q t next) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-add-out ts-add-q ts-add-reg ts-launch-word ts-addr-pack s14-public-limit-term
          ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-addr-two-fitted-reads-load-the-original-x-and-projection-cells-for-addition
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-addr-clock-p pc 0 row read) (ts-addr-clock-p pc 1 row hold))
    (and (equal (svex-eval (ts-x-out nil) issue) (ts-x-word row prior))
         (equal (svex-eval (ts-add-out nil) issue) (ts-addr-projection-word row prior)))))
 :hints (("Goal" :use ((:instance ts-addr-two-physical-clocks-deliver-the-original-cells (high nil))
               (:instance ts-addr-two-physical-clocks-deliver-the-original-cells (high t)))
   :in-theory (union-theories '(ts-addr-projection-word ts-addr-pack-is-the-joined-operand ts-addr-pack-ignores-upper-framing (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-ap-add-word (x y) (loghead 64 (+ (logext 16 x) (logext 40 y))))
(local (defthmd ts-ap-numerical-sign
 (implies (and (posp width) (integerp (svex-eval form env)))
    (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-ap-numerical-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env)))
    (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(local (defthmd ts-ap-numerical-issue
 (let ((x (svex-eval (ts-x-out nil) env)) (y (svex-eval (ts-add-out nil) env)))
  (implies (and (unsigned-byte-p 16 x) (unsigned-byte-p 40 y)) (equal (svex-eval (ts-add-sum) env) (ts-ap-add-word x y))))
 :hints (("Goal" :in-theory (union-theories '(ts-ap-add-word ts-add-sum ts-ap-numerical-add ts-ap-numerical-sign
    ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward (:e posp) (:e natp) (:t logext)
    (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ap-live-p (pc age env)
 (and (member-equal pc '(57 88)) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env)
      (implies (and (equal pc 57) (equal age 2)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))))
(defun ts-ap-defined-p (age env)
 (if (equal age 2) (and (unsigned-byte-p 16 (svex-eval (ts-x-out nil) env)) (unsigned-byte-p 40 (svex-eval (ts-add-out nil) env)))
     (unsigned-byte-p 64 (svex-eval (ts-add-simple nil) env))))
(local (defthmd ts-ap-live-sets-guard
 (implies (and (ts-ap-live-p pc age env) (ts-ap-defined-p age env)) (equal (svex-eval (ts-ap-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ap-live-p ts-ap-defined-p ts-ap-guard ts-ap-extra ts-add-guard
       ts-addr-cursor-value ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true
       ts-product-clock-defined-operands-p m5d-vg-all ts-addr-eval-bitand ts-row-eval-of-integer member-equal endp car-cons cdr-cons
       (:e natp) (:e integerp) (:e 4vec-bitand) (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-linked-ages
 (implies (and (member-equal pc '(57 88)) (member-equal age '(2 3 4 5 6 7)))
   (equal (svex-eval (ts-ap-qualified pc age t) env) (svex-eval (ts-ap-qualified pc age nil) env)))
 :hints (("Goal" :use (ts-ap-route-57-2 ts-ap-route-57-3 ts-ap-route-57-4 ts-ap-route-57-5 ts-ap-route-57-6 ts-ap-route-57-7 ts-ap-route-88-2 ts-ap-route-88-3 ts-ap-route-88-4 ts-ap-route-88-5 ts-ap-route-88-6 ts-ap-route-88-7)
       :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ap-the-two-residual-adds-produce-and-retain-the-signed-sum
 (implies (and (ts-ap-live-p pc age env) (ts-ap-defined-p age env))
  (equal (svex-eval (if (equal age 7) (ts-norm-a "a_q" t) (ts-add-simple t)) env)
       (if (equal age 2) (ts-ap-add-word (svex-eval (ts-x-out nil) env) (svex-eval (ts-add-out nil) env))
                          (svex-eval (ts-add-simple nil) env))))
 :hints (("Goal" :use (ts-ap-live-sets-guard ts-ap-linked-ages ts-ap-numerical-issue
         (:instance ts-probability-true-guard-selects-the-expression (en (ts-ap-guard pc age)) (rhs (ts-ap-output age t)))
         (:instance ts-probability-true-guard-selects-the-expression (en (ts-ap-guard pc age)) (rhs (ts-ap-output age nil))))
    :in-theory (union-theories '(ts-ap-live-p ts-ap-defined-p ts-ap-qualified ts-ap-output ts-qd-selected)
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-ap-count (n) (if (zp n) 0 (1+ (ts-ap-count (1- n))))))
(local (defthmd ts-ap-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-ap-count n) :in-theory (union-theories '((:induction ts-ap-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))

(defun ts-ap-window-p (pc row pins prior)
 (and (member-equal pc '(57 88)) (unsigned-byte-p 6 row) (ts-ssm-window-p 8 pc pins prior)
      (equal (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior)) row)
      (equal (svex-eval (ts-gain-row) (ts-mp-env-at 1 pins prior)) row)
      (implies (equal pc 57) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior))))))
(local (defthmd ts-ap-window-gives-inputs-at-issue
 (let ((issue (ts-mp-env-at 2 pins prior)))
 (implies (ts-ap-window-p pc row pins prior)
   (and (equal (svex-eval (ts-x-out nil) issue) (ts-x-word row prior))
        (equal (svex-eval (ts-add-out nil) issue) (ts-addr-projection-word row prior)))))
 :hints (("Goal" :use ((:instance ts-ap-window-clock (n 8) (i 0))
                       (:instance ts-ap-window-clock (n 8) (i 1))
                       (:instance ts-addr-two-fitted-reads-load-the-original-x-and-projection-cells-for-addition
                         (p (nth 0 pins)) (q (nth 1 pins)) (r (nth 2 pins))))
  :in-theory (union-theories '(ts-ap-window-p ts-addr-clock-p ts-mp-env-at ts-mp-state-at ts-factor-rising-env
        (:e zp) (:e binary-+) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-age-gives-the-live-clock
 (implies (and (member-equal i '(2 3 4 5 6 7)) (ts-ap-window-p pc row pins prior))
   (and (ts-ap-live-p pc i (ts-mp-env-at i pins prior)) (ts-qn-bits-p (nth i pins))))
 :hints (("Goal" :use ((:instance ts-ap-window-clock (n 8)))
   :in-theory (union-theories '(ts-ap-live-p ts-ap-window-p member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp)
         (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-register-follows-the-clock
 (implies (and (ts-qn-bits-p p) (member-equal name '("a_q" "simple_value")))
  (equal (svex-eval (ts-norm-a name nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-norm-a name t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-a ts-rad-a-physical-state-word-follows-one-clock
   member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e cons)
   (:e ts-head-weight-path-compatible-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-ap-indexed-physical-clock
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (member-equal name '("a_q" "simple_value")))
   (equal (svex-eval (ts-norm-a name nil) (ts-qn-env next (ts-mp-state-at (1+ i) pins prior)))
          (svex-eval (ts-norm-a name t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-ap-register-follows-the-clock (prior (ts-mp-state-at i pins prior)) (p (nth i pins)) (q next)))
  :expand ((ts-mp-state-at (1+ i) pins prior))
  :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env natp zp ts-ap-next-index-arithmetic (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-from-issue-to-store-at-one-age
 (let* ((env (ts-mp-env-at i pins prior)) (after (ts-qn-env next (ts-mp-state-at (1+ i) pins prior))))
  (implies (and (member-equal i '(2 3 4 5 6 7)) (ts-ap-window-p pc row pins prior)
         (ts-ap-defined-p i env))
     (equal (svex-eval (if (equal i 7) (ts-norm-a "a_q" nil) (ts-add-simple nil)) after)
       (if (equal i 2) (ts-ap-add-word (svex-eval (ts-x-out nil) env) (svex-eval (ts-add-out nil) env))
                        (svex-eval (ts-add-simple nil) env)))))
 :hints (("Goal" :use (ts-ap-age-gives-the-live-clock
        (:instance ts-ap-the-two-residual-adds-produce-and-retain-the-signed-sum (age i) (env (ts-mp-env-at i pins prior)))
        (:instance ts-ap-indexed-physical-clock (name "a_q"))
        (:instance ts-ap-indexed-physical-clock (name "simple_value")))
   :in-theory (union-theories '(ts-norm-a ts-add-simple member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp)
               (:e member-equal) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ap-word-is-defined
 (unsigned-byte-p 64 (ts-ap-add-word x y))
 :hints (("Goal" :in-theory (enable ts-ap-add-word bitops::unsigned-byte-p-of-loghead)))))
(defthmd ts-ap-the-residual-add-instruction-writes-the-sum-of-the-original-two-ram-cells
 (let ((x (ts-x-word row prior)) (y (ts-addr-projection-word row prior)))
  (implies (and (ts-ap-window-p pc row pins prior) (unsigned-byte-p 16 x) (unsigned-byte-p 40 y))
   (equal (svex-eval (ts-norm-a "a_q" nil) (ts-qn-env next (ts-mp-state-at 8 pins prior))) (ts-ap-add-word x y))))
 :hints (("Goal" :use (ts-ap-window-gives-inputs-at-issue (:instance ts-ap-word-is-defined (x (ts-x-word row prior)) (y (ts-addr-projection-word row prior))) (:instance ts-ap-from-issue-to-store-at-one-age (i 2) (next (nth 3 pins)))
          (:instance ts-ap-from-issue-to-store-at-one-age (i 3) (next (nth 4 pins)))
          (:instance ts-ap-from-issue-to-store-at-one-age (i 4) (next (nth 5 pins)))
          (:instance ts-ap-from-issue-to-store-at-one-age (i 5) (next (nth 6 pins)))
          (:instance ts-ap-from-issue-to-store-at-one-age (i 6) (next (nth 7 pins)))
          (:instance ts-ap-from-issue-to-store-at-one-age (i 7)))
      :in-theory (union-theories '(ts-ap-defined-p ts-mp-env-at (:e member-equal) (:e binary-+) (:e equal))
                 (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ap-add-clocks-preserve-every-original-x-cell
 (implies (and (member-equal pc '(57 88)) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-ap-count n) :in-theory (union-theories '((:induction ts-ap-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-ssm-window-p ts-factor-clock-p ts-mp-env-at ts-mp-state-at member-equal
        (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-ap-after-row (adds clips prior) (ts-mp-state-at 8 clips (ts-mp-state-at 8 adds prior)))
(defun ts-ap-row-p (pc row adds clips prior)
 (and (equal (len adds) 8) (equal (len clips) 8) (ts-ap-window-p pc row adds prior)
      (ts-rw-window-p 8 (1+ pc) row clips (ts-mp-state-at 8 adds prior))))
(local (defthmd ts-ap-zero-env
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-ap-signed-residual-sum-is-representable-in-64-bits
 (equal (logext 64 (ts-ap-add-word x y)) (+ (logext 16 x) (logext 40 y))) :rule-classes nil))
(defun ts-ap-model-residual (x y) (acl2::s14-m1-op :sat (+ (logext 16 x) (logext 40 y)) 0 0))
(local (defthmd ts-ap-clipping-is-the-original-service-operation
 (equal (ts-norm-reference-word (ts-ap-add-word x y)) (loghead 16 (ts-ap-model-residual x y)))
 :hints (("Goal" :use ts-ap-signed-residual-sum-is-representable-in-64-bits
    :in-theory (e/d (ts-ap-model-residual ts-norm-reference-word acl2::s14-m1-op acl2::tp-value) (ts-ap-add-word logext loghead))
    :do-not-induct t))))
(defthmd ts-ap-both-sixteen-clock-residuals-install-the-clipped-sum-of-the-original-cells
 (let ((x (ts-x-word row prior)) (y (ts-addr-projection-word row prior)))
  (implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe)
                (unsigned-byte-p 16 x) (unsigned-byte-p 40 y))
   (equal (ts-x-word probe (ts-ap-after-row adds clips prior))
          (if (equal probe row) (loghead 16 (ts-ap-model-residual x y)) (ts-x-word probe prior)))))
 :hints (("Goal" :use ((:instance ts-ap-the-residual-add-instruction-writes-the-sum-of-the-original-two-ram-cells
        (pins adds) (next (nth 0 clips)))
      (:instance ts-ap-add-clocks-preserve-every-original-x-cell (n 8) (pins adds))
      (:instance ts-rw-both-residual-stores-write-the-saturated-original-scalar-and-preserve-the-other-63-cells
        (pc (1+ pc)) (pins clips) (prior (ts-mp-state-at 8 adds prior))))
   :in-theory (union-theories '(ts-ap-after-row ts-ap-row-p ts-ap-window-p ts-ap-zero-env ts-ap-word-is-defined
              ts-ap-clipping-is-the-original-service-operation (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ap-original-row-interval
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe))
   (and (natp row) (natp probe) (equal (and (<= row probe) (< probe (+ row 1))) (equal row probe))
        (equal (and (<= row probe) (< probe (+ 1 row))) (equal row probe))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-ap-sat-is-a16
 (implies (integerp z) (equal (logext 16 (loghead 16 (acl2::s14-m1-op :sat z 0 0))) (acl2::s14-m1-op :sat z 0 0)))
 :hints (("Goal" :use ((:instance acl2::s14-m1-sat-producing-an-a16-value (acl2::value z)))
          :in-theory (enable acl2::logext-identity)))))
(defthmd ts-ap-the-physical-residual-row-refines-the-original-trained-program
 (let* ((y (ts-addr-projection-word row prior)) (rom (acl2::stories260k-fixed-rom))
        (next-ram (acl2::s14-residual-run 1 row ell pos ram rom tape))
        (actual (ts-x-word probe (ts-ap-after-row adds clips prior))))
  (implies (and (ts-ap-row-p pc row adds clips prior) (unsigned-byte-p 6 probe) (ts-ref-x-ram-agrees-p prior ram tape)
                (unsigned-byte-p 40 y) (equal (logext 40 y) (acl2::tp-read (list :out row) ram rom tape)))
     (and (unsigned-byte-p 16 actual)
          (equal (logext 16 actual) (acl2::tp-read (list :x probe) next-ram rom tape)))))
 :hints (("Goal" :use (ts-ap-both-sixteen-clock-residuals-install-the-clipped-sum-of-the-original-cells
       ts-ap-original-row-interval (:instance ts-ap-sat-is-a16 (z (+ (logext 16 (ts-x-word row prior)) (logext 40 (ts-addr-projection-word row prior))))) ts-ref-x-ram-agrees-p-necc (:instance ts-ref-x-ram-agrees-p-necc (probe row))
       (:instance acl2::s14-residual-rows-saturate-precisely-the-coordinates-they-visit
              (acl2::n 1) (acl2::i row) (acl2::q probe) (acl2::ell ell) (acl2::pos pos)
              (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :cases ((equal row probe))
   :in-theory (union-theories '(ts-ap-row-p ts-ap-window-p ts-ap-model-residual (:t logext)
        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
