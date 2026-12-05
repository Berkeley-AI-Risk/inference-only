; Trace the attention and gate RAM words through the fitted fit03 read and hold clocks to the projection multiplier.
(in-package "SV")
(include-book "fitted-trained-coefficient-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Decode the actual 32 read lanes in the low plane of each input RAM.
(defun ts-ac-name (gatep) (if gatep "gate" "att"))
(defun ts-ac-path (gatep name) (ts-mw-path (ts-ac-name gatep) nil name))
(defun ts-ac-q (high next) (ts-add-reg (ts-ac-path high "bp_reg_sync") next))
(defun ts-ac-bank (high) (ts-add-reg (ts-ac-path high "ram_MEM") nil))
(defun ts-ac-first-lane (high)
 (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-ac-q high t))))
(defun ts-ac-read-enable (high) (ts-head-activation-argument 0 (ts-ac-first-lane high)))
(defun ts-ac-read-base (high)
 (ts-head-activation-argument 0 (ts-head-activation-argument 1 (ts-ac-first-lane high))))
(defun ts-ac-framed (high) (svex-call 'concat (list 16384 (ts-ac-bank high) (4vec-x))))
(defun ts-ac-lanes (high)
 (ts-row-read-lanes 32 0 (ts-ac-read-base high) (ts-ac-read-enable high) (ts-ac-framed high) (ts-ac-q high nil)))
(defun ts-ac-plane-next (high) (svex-call 'concat (list 32 (ts-ac-lanes high) 0)))
(defthmd ts-ac-both-input-banks-use-the-fitted-thirty-two-read-lanes
 (implies (booleanp high) (equal (svex-eval (ts-ac-q high t) env) (svex-eval (ts-ac-plane-next high) env)))
 :hints (("Goal" :cases (high)
   :use ((:instance svex-rewrite-top-correct (x (ts-ac-q high t))) (:instance svex-rewrite-top-correct (x (ts-ac-plane-next high))))
   :in-theory (union-theories '(booleanp (:e ts-ac-q) (:e ts-ac-plane-next) (:e svex-rewrite-top) (:e equal))
                                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ac-width (gatep) (if gatep 8 6))
(defun ts-ac-guard (gatep age)
 (m5d-vg-all (list (ts-factor-cursor (if gatep 85 54) age)
       (ts-head-clock-sized (ts-ac-width gatep) (ts-launch-observe :column)))))
(defun ts-ac-base (gatep)
 (svex-call 'concat (list 5 0 (s14-public-limit-term (ts-ac-width gatep) (ts-launch-observe :column)))))
(defun ts-ac-qualified (gatep age address actual)
 (ts-qd-selected (ts-ac-guard gatep age)
   (if address (if actual (ts-ac-read-base gatep) (ts-ac-base gatep))
      (if actual (ts-ac-read-enable gatep) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-ac-qualified t 0 t t) (ts-ac-qualified t 0 t nil) ts-ac-gate-address)
(ts-factor-compare (ts-ac-qualified t 0 nil t) (ts-ac-qualified t 0 nil nil) ts-ac-gate-enable)
(ts-factor-compare (ts-ac-qualified t 1 nil t) (ts-ac-qualified t 1 nil nil) ts-ac-gate-hold)
(ts-factor-compare (ts-ac-qualified nil 0 t t) (ts-ac-qualified nil 0 t nil) ts-ac-attention-address)
(ts-factor-compare (ts-ac-qualified nil 0 nil t) (ts-ac-qualified nil 0 nil nil) ts-ac-attention-enable)
(ts-factor-compare (ts-ac-qualified nil 1 nil t) (ts-ac-qualified nil 1 nil nil) ts-ac-attention-hold)

; Interpret the bit-level read, column and hold controls.
(local (defthmd ts-ac-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ac-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(defun ts-ac-clock-p (bank age row env)
 (and (ts-factor-clock-p (if bank 85 54) age env)
      (equal (svex-eval (ts-launch-observe :column) env) row)
      (unsigned-byte-p (ts-ac-width bank) row)))
(local (defthmd ts-ac-limit
 (implies (and (natp width) (unsigned-byte-p width (svex-eval form env)))
   (equal (svex-eval (s14-public-limit-term width form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-ac-wide
 (implies (unsigned-byte-p (ts-ac-width bank) row) (unsigned-byte-p 9 row))
 :hints (("Goal" :in-theory (enable ts-ac-width unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ac-base-numeric
 (implies (unsigned-byte-p (ts-ac-width bank) (svex-eval (ts-launch-observe :column) env))
   (equal (svex-eval (ts-ac-base bank) env) (* 32 (svex-eval (ts-launch-observe :column) env))))
 :hints (("Goal" :cases (bank) :in-theory (union-theories '(ts-ac-base ts-ac-width ts-row-eval-constant-width-concat ts-ac-limit
    ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal))
    (theory 'minimal-theory)) :use ((:instance ts-sampler-row-base-numerical-value (row (svex-eval (ts-launch-observe :column) env))) (:instance ts-ac-wide (row (svex-eval (ts-launch-observe :column) env))))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-read-guard-is-one
 (implies (and (member-equal age '(0 1)) (ts-ac-clock-p bank age row env))
   (equal (svex-eval (ts-ac-guard bank age) env) 1))
 :hints (("Goal" :cases (bank) :in-theory (union-theories '(ts-ac-clock-p ts-ac-guard ts-ac-width
     ts-factor-cursor ts-factor-clock-p ts-ac-known-equality ts-ac-eval-bitand ts-product-clock-defined-size-makes-the-test-true
     m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp)
     (:e natp) (:e integerp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-both-ports-at-read-or-hold
 (implies (and (booleanp bank) (member-equal age '(0 1)) (implies address (equal age 0)) (booleanp address))
   (equal (svex-eval (ts-ac-qualified bank age address t) env) (svex-eval (ts-ac-qualified bank age address nil) env)))
 :hints (("Goal" :use (ts-ac-attention-address ts-ac-attention-enable ts-ac-attention-hold ts-ac-gate-address ts-ac-gate-enable ts-ac-gate-hold)
  :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ac-output-projections-read-the-current-input-column-and-hold-it
 (implies (and (ts-ac-clock-p bank age row env) (member-equal age '(0 1)) (booleanp bank))
   (and (equal (svex-eval (ts-ac-read-enable bank) env) (if (equal age 0) 1 0))
        (implies (equal age 0)
          (equal (svex-eval (ts-ac-read-base bank) env) (* 32 row)))))
 :hints (("Goal" :use (ts-ac-read-guard-is-one (:instance ts-ac-both-ports-at-read-or-hold (address nil))
       (:instance ts-ac-both-ports-at-read-or-hold (address t))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ac-guard bank age)) (rhs (ts-ac-read-enable bank)))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ac-guard bank age)) (rhs (ts-ac-read-base bank)))

       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ac-guard bank age)) (rhs (ts-ac-base bank)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ac-guard bank age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ac-guard bank age)) (rhs 0)))
   :cases (bank (equal age 0))
   :in-theory (union-theories '(ts-ac-clock-p ts-ac-qualified ts-qd-selected ts-ac-base-numeric
      ts-row-eval-of-integer (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ac-a-qualified-read-loads-the-addressed-projection-plane
 (implies (and (booleanp high) (ts-ac-clock-p high 0 row env))
  (equal (svex-eval (ts-ac-q high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-ac-bank high) env))))
 :hints (("Goal" :use (ts-ac-both-input-banks-use-the-fitted-thirty-two-read-lanes
       (:instance ts-ac-output-projections-read-the-current-input-column-and-hold-it (age 0) (bank high))
       (:instance ts-row-word-ignores-upper-end-of-physical-plane (word (svex-eval (ts-ac-bank high) env)))
       (:instance ts-ac-wide (bank high)) ts-row-base-is-an-eligible-read-address
       (:instance ts-row-read-lanes-form-selected-slice (n 32) (bit 0) (base (ts-ac-read-base high)) (en (ts-ac-read-enable high))
                  (raw (ts-ac-framed high)) (q (ts-ac-q high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-ac-clock-p booleanp ts-ac-plane-next ts-ac-lanes ts-ac-framed ts-row-eval-constant-width-concat
       ts-row-eval-of-integer svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp fix
       acl2::unicity-of-0 acl2::commutativity-of-+ (:e integerp) (:e natp) (:e binary-+) (:e bitp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-ac-low-plane-hold
 (equal (4vec-concat 32 (4vec-part-select 0 32 word) 0) (4vec-concat 32 word 0))))
(defthmd ts-ac-a-qualified-hold-keeps-the-projection-output
 (implies (and (booleanp high) (ts-ac-clock-p high 1 row env))
   (equal (svex-eval (ts-ac-q high t) env) (4vec-concat 32 (svex-eval (ts-ac-q high nil) env) 0)))
 :hints (("Goal" :use (ts-ac-both-input-banks-use-the-fitted-thirty-two-read-lanes
       (:instance ts-ac-output-projections-read-the-current-input-column-and-hold-it (age 1) (bank high))
       (:instance ts-head-activation-disabled-lanes-hold-without-address (n 32) (bit 0) (base (ts-ac-read-base high))
           (en (ts-ac-read-enable high)) (raw (ts-ac-framed high)) (q (ts-ac-q high nil))))
    :cases (high)
    :in-theory (union-theories '(booleanp ts-ac-plane-next ts-ac-lanes ts-row-eval-constant-width-concat ts-row-eval-of-integer
         (:e integerp) (:e natp) (:e member-equal) (:e equal) ts-ac-low-plane-hold)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



; Carry the old source-memory word through both rising edges.
(defun ts-ac-plane-word (high row prior)
 (4vec-part-select (* 32 row) 32 (svex-env-lookup (s14-public-register-key (ts-ac-path high "ram_MEM")) prior)))
(local (defthmd ts-ac-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-projection-ram-binding
 (implies (booleanp high) (equal (svex-eval (ts-ac-bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-ac-path high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :use ((:instance ts-ac-old-register-lookup (path (ts-ac-path high "ram_MEM"))))
    :in-theory (union-theories '(booleanp ts-ac-bank (:e ts-ac-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-actual-clock-transports-register
  (implies (and (ts-qn-bits-p p) (ts-head-weight-path-compatible-p path))
   (equal (svex-eval (ts-add-reg path nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-add-reg path t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-ac-old-register-lookup (p q) (prior (ts-row-state-after prior p)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name path) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-add-reg ts-row-state-after (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-projection-read-register-follows-the-clock
 (implies (and (booleanp high) (ts-qn-bits-p p))
   (equal (svex-eval (ts-ac-q high nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-ac-q high t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (high) :use ((:instance ts-ac-actual-clock-transports-register (path (ts-ac-path high "bp_reg_sync"))))
    :in-theory (union-theories '(booleanp ts-ac-q (:e ts-ac-path) (:e ts-head-weight-path-compatible-p) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-two-clocks-deliver-the-original-plane
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
       (ts-ac-clock-p high 0 row read) (ts-ac-clock-p high 1 row hold))
    (equal (svex-eval (ts-ac-q high nil) issue) (4vec-concat 32 (ts-ac-plane-word high row prior) 0))))
 :hints (("Goal" :use (
       ts-ac-projection-read-register-follows-the-clock
       (:instance ts-ac-projection-read-register-follows-the-clock (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-ac-a-qualified-read-loads-the-addressed-projection-plane (env (ts-qn-env p prior)))
       (:instance ts-ac-a-qualified-hold-keeps-the-projection-output (env (ts-factor-rising-env p q prior))))
    :in-theory (union-theories '(ts-ac-clock-p ts-ac-plane-word ts-ac-projection-ram-binding ts-factor-rising-env)
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ac-multiplier-input-is-the-low-sixteen-read-bits
  (implies (booleanp high)
    (equal (svex-eval (ts-mw-activation (if high 85 54)) env)
           (4vec-concat 16 (svex-eval (ts-ac-q high nil) env) 0)))
  :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp ts-ac-q ts-ac-path ts-ac-name ts-mw-activation ts-launch-word
       ts-add-reg s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-ac-low-sixteen-ignore-read-register-padding
 (equal (4vec-concat 16 (4vec-concat 32 word 0) 0) (4vec-concat 16 word 0))))
(defun ts-ac-source-word (high column prior)
  (4vec-concat 16 (ts-ac-plane-word high column prior) 0))
(defthmd ts-ac-both-output-projections-deliver-the-original-addressed-activation-at-issue
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
   (implies (and (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
                 (ts-ac-clock-p high 0 column read) (ts-ac-clock-p high 1 column hold))
     (equal (svex-eval (ts-mw-activation (if high 85 54)) issue)
            (ts-ac-source-word high column prior))))
 :hints (("Goal" :use ((:instance ts-ac-two-clocks-deliver-the-original-plane (row column))
      (:instance ts-ac-multiplier-input-is-the-low-sixteen-read-bits (env (ts-factor-rising-env q r (ts-row-state-after prior p)))))
    :in-theory (union-theories '(ts-ac-source-word ts-ac-low-sixteen-ignore-read-register-padding) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
