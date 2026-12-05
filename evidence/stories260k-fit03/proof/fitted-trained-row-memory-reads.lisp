; Connect the six trained accumulator memories to projection and SwiGLU arithmetic.
(in-package "SV")
(include-book "fitted-trained-divisions-and-swiglu" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-fr-banks* '(:q :k :v :out :gate :up))
(defun ts-fr-bank-name (bank)
 (case bank (:q "q") (:k "k") (:v "v") (:out "out") (:gate "gate") (otherwise "up")))
(defun ts-fr-width (bank) (case bank ((:k :v) 5) ((:q :out) 6) (otherwise 8)))
(defun ts-fr-readers (bank)
 (case bank (:q '(11 12)) (:k '(15 16 38)) (:v '(19 20 39)) (:out '(54 55 57 85 86 88))
       (:gate '(68 69 75 77 78)) (otherwise '(72 73 78))))
(defun ts-fr-path (bank high name) (ts-mw-path (ts-fr-bank-name bank) high name))
(defun ts-fr-q (bank high next) (ts-add-reg (ts-fr-path bank high "bp_reg_sync") next))
(defun ts-fr-ram (bank high) (ts-add-reg (ts-fr-path bank high "ram_MEM") nil))
(defun ts-fr-lane-zero (bank high) (ts-head-activation-argument 1 (ts-head-activation-argument 1 (ts-fr-q bank high t))))
(defun ts-fr-enable (bank high) (ts-head-activation-argument 0 (ts-fr-lane-zero bank high)))
(defun ts-fr-base (bank high) (ts-head-activation-argument 0 (ts-head-activation-argument 1 (ts-fr-lane-zero bank high))))
(defun ts-fr-framed (bank high) (svex-call 'concat (list 16384 (ts-fr-ram bank high) (4vec-x))))
(defun ts-fr-lanes (bank high)
 (ts-row-read-lanes 32 0 (ts-fr-base bank high) (ts-fr-enable bank high) (ts-fr-framed bank high) (ts-fr-q bank high nil)))
(defun ts-fr-next (bank high) (svex-call 'concat (list 32 (ts-fr-lanes bank high) 0)))
(defthmd ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
 (implies (and (member-equal bank *ts-fr-banks*) (booleanp high))
   (equal (svex-eval (ts-fr-q bank high t) env) (svex-eval (ts-fr-next bank high) env)))
 :hints (("Goal" :cases (high)
   :use ((:instance svex-rewrite-top-correct (x (ts-fr-q bank high t))) (:instance svex-rewrite-top-correct (x (ts-fr-next bank high))))
   :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
      (:e ts-fr-q) (:e ts-fr-next) (:e svex-rewrite-top) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-fr-guard (bank age)
 (m5d-vg-all (list (ts-gm-clock (ts-fr-readers bank) age) (ts-head-clock-sized (ts-fr-width bank) (ts-gain-row)))))
(defun ts-fr-expected-base (bank) (svex-call 'concat (list 5 0 (s14-public-limit-term (ts-fr-width bank) (ts-gain-row)))))
(defun ts-fr-port (bank age addr actual)
 (ts-qd-selected (ts-fr-guard bank age)
  (if addr (if actual (ts-fr-base bank nil) (ts-fr-expected-base bank))
      (if actual (ts-fr-enable bank nil) (if (equal age 0) 1 0)))))
(ts-factor-compare (ts-fr-port :q 0 t t) (ts-fr-port :q 0 t nil) ts-fr-q-row)
(ts-factor-compare (ts-fr-port :q 0 nil t) (ts-fr-port :q 0 nil nil) ts-fr-q-read)
(ts-factor-compare (ts-fr-port :q 1 nil t) (ts-fr-port :q 1 nil nil) ts-fr-q-hold)
(ts-factor-compare (ts-fr-port :k 0 t t) (ts-fr-port :k 0 t nil) ts-fr-k-row)
(ts-factor-compare (ts-fr-port :k 0 nil t) (ts-fr-port :k 0 nil nil) ts-fr-k-read)
(ts-factor-compare (ts-fr-port :k 1 nil t) (ts-fr-port :k 1 nil nil) ts-fr-k-hold)
(ts-factor-compare (ts-fr-port :v 0 t t) (ts-fr-port :v 0 t nil) ts-fr-v-row)
(ts-factor-compare (ts-fr-port :v 0 nil t) (ts-fr-port :v 0 nil nil) ts-fr-v-read)
(ts-factor-compare (ts-fr-port :v 1 nil t) (ts-fr-port :v 1 nil nil) ts-fr-v-hold)
(ts-factor-compare (ts-fr-port :out 0 t t) (ts-fr-port :out 0 t nil) ts-fr-out-row)
(ts-factor-compare (ts-fr-port :out 0 nil t) (ts-fr-port :out 0 nil nil) ts-fr-out-read)
(ts-factor-compare (ts-fr-port :out 1 nil t) (ts-fr-port :out 1 nil nil) ts-fr-out-hold)
(ts-factor-compare (ts-fr-port :gate 0 t t) (ts-fr-port :gate 0 t nil) ts-fr-gate-row)
(ts-factor-compare (ts-fr-port :gate 0 nil t) (ts-fr-port :gate 0 nil nil) ts-fr-gate-read)
(ts-factor-compare (ts-fr-port :gate 1 nil t) (ts-fr-port :gate 1 nil nil) ts-fr-gate-hold)
(ts-factor-compare (ts-fr-port :up 0 t t) (ts-fr-port :up 0 t nil) ts-fr-up-row)
(ts-factor-compare (ts-fr-port :up 0 nil t) (ts-fr-port :up 0 nil nil) ts-fr-up-read)
(ts-factor-compare (ts-fr-port :up 1 nil t) (ts-fr-port :up 1 nil nil) ts-fr-up-hold)

(local (defthmd ts-fr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fr-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-fr-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-fr-known-equality ts-fr-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-fr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(defun ts-fr-clock-p (pc bank age row env)
 (and (member-equal bank *ts-fr-banks*) (member-equal pc (ts-fr-readers bank)) (ts-factor-clock-p pc age env)
   (unsigned-byte-p (ts-fr-width bank) row) (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-fr-limit
 (implies (and (natp width) (unsigned-byte-p width (svex-eval form env)))
   (equal (svex-eval (s14-public-limit-term width form) env) (svex-eval form env)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-fr-wide
 (implies (unsigned-byte-p (ts-fr-width bank) row) (unsigned-byte-p 9 row))
 :hints (("Goal" :in-theory (enable ts-fr-width unsigned-byte-p integer-range-p)))))
(local (defthmd ts-fr-base-numeric
 (implies (unsigned-byte-p (ts-fr-width bank) (svex-eval (ts-gain-row) env))
   (equal (svex-eval (ts-fr-expected-base bank) env) (* 32 (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :cases ((member-equal bank '(:k :v)) (member-equal bank '(:q :out))) :in-theory (union-theories '(ts-fr-expected-base ts-fr-width member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) ts-row-eval-constant-width-concat ts-fr-limit
    ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal))
    (theory 'minimal-theory)) :use ((:instance ts-sampler-row-base-numerical-value (row (svex-eval (ts-gain-row) env))) (:instance ts-fr-wide (row (svex-eval (ts-gain-row) env))))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-read-guard-is-one
 (implies (and (member-equal age '(0 1)) (ts-fr-clock-p pc bank age row env)) (equal (svex-eval (ts-fr-guard bank age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fr-clock-p ts-fr-guard ts-fr-readers ts-fr-width ts-gm-clock ts-factor-clock-p
     ts-fr-sites-equality ts-fr-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fr-eval-bitand
     ts-row-eval-of-integer member-equal endp (:e integer-listp) (:e integerp) (:e 4vec-bitand) car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-both-ports-at-read-or-hold
 (implies (and (member-equal bank *ts-fr-banks*) (member-equal age '(0 1)) (implies address (equal age 0)) (booleanp address))
   (equal (svex-eval (ts-fr-port bank age address t) env) (svex-eval (ts-fr-port bank age address nil) env)))
 :hints (("Goal" :use (ts-fr-q-row ts-fr-q-read ts-fr-q-hold ts-fr-k-row ts-fr-k-read ts-fr-k-hold ts-fr-v-row ts-fr-v-read ts-fr-v-hold ts-fr-out-row ts-fr-out-read ts-fr-out-hold ts-fr-gate-row ts-fr-gate-read ts-fr-gate-hold ts-fr-up-row ts-fr-up-read ts-fr-up-hold)
  :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-both-planes-share-their-address-and-enable
 (implies (member-equal bank *ts-fr-banks*)
    (and (equal (ts-fr-enable bank t) (ts-fr-enable bank nil)) (equal (ts-fr-base bank t) (ts-fr-base bank nil))))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
       (:e ts-fr-enable) (:e ts-fr-base) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fr-the-six-readers-address-the-current-row-and-hold-it-through-issue
 (implies (and (booleanp high) (ts-fr-clock-p pc bank age row env) (member-equal age '(0 1)))
   (and (equal (svex-eval (ts-fr-enable bank high) env) (if (equal age 0) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-fr-base bank high) env) (* 32 row)))))
 :hints (("Goal" :use (ts-fr-read-guard-is-one (:instance ts-fr-both-ports-at-read-or-hold (address nil))
       (:instance ts-fr-both-ports-at-read-or-hold (address t))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fr-guard bank age)) (rhs (ts-fr-enable bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fr-guard bank age)) (rhs (ts-fr-base bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fr-guard bank age)) (rhs (ts-fr-expected-base bank)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fr-guard bank age)) (rhs 1))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-fr-guard bank age)) (rhs 0)))
   :cases (high (equal age 0))
   :in-theory (union-theories '(ts-fr-clock-p ts-fr-both-planes-share-their-address-and-enable ts-fr-port ts-qd-selected ts-fr-base-numeric
       ts-row-eval-of-integer booleanp (:e booleanp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-fr-a-qualified-read-loads-the-addressed-projection-plane
 (implies (and (booleanp high) (ts-fr-clock-p pc bank 0 row env))
  (equal (svex-eval (ts-fr-q bank high t) env) (4vec-part-select (* 32 row) 32 (svex-eval (ts-fr-ram bank high) env))))
 :hints (("Goal" :use (ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-fr-the-six-readers-address-the-current-row-and-hold-it-through-issue (age 0))
       (:instance ts-row-word-ignores-upper-end-of-physical-plane (word (svex-eval (ts-fr-ram bank high) env)))
       ts-fr-wide ts-row-base-is-an-eligible-read-address
       (:instance ts-row-read-lanes-form-selected-slice (n 32) (bit 0) (base (ts-fr-base bank high)) (en (ts-fr-enable bank high))
                  (raw (ts-fr-framed bank high)) (q (ts-fr-q bank high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-fr-clock-p booleanp ts-fr-next ts-fr-lanes ts-fr-framed ts-row-eval-constant-width-concat
       ts-row-eval-of-integer svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind) natp fix
       acl2::unicity-of-0 acl2::commutativity-of-+ (:e integerp) (:e natp) (:e binary-+) (:e bitp) (:e member-equal) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-fr-low-plane-hold
 (equal (4vec-concat 32 (4vec-part-select 0 32 word) 0) (4vec-concat 32 word 0))))
(defthmd ts-fr-a-qualified-hold-keeps-the-projection-output
 (implies (and (booleanp high) (ts-fr-clock-p pc bank 1 row env))
   (equal (svex-eval (ts-fr-q bank high t) env) (4vec-concat 32 (svex-eval (ts-fr-q bank high nil) env) 0)))
 :hints (("Goal" :use (ts-fr-all-twelve-planes-use-the-fitted-thirty-two-read-lanes
       (:instance ts-fr-the-six-readers-address-the-current-row-and-hold-it-through-issue (age 1))
       (:instance ts-head-activation-disabled-lanes-hold-without-address (n 32) (bit 0) (base (ts-fr-base bank high))
           (en (ts-fr-enable bank high)) (raw (ts-fr-framed bank high)) (q (ts-fr-q bank high nil))))
    :cases (high)
    :in-theory (union-theories '(ts-fr-clock-p booleanp ts-fr-next ts-fr-lanes ts-row-eval-constant-width-concat ts-row-eval-of-integer
         (:e integerp) (:e natp) (:e member-equal) (:e equal) ts-fr-low-plane-hold)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))



; Carry the old source-memory word through both rising edges.
(defun ts-fr-plane-word (bank high row prior)
 (4vec-part-select (* 32 row) 32 (svex-env-lookup (s14-public-register-key (ts-fr-path bank high "ram_MEM")) prior)))
(local (defthmd ts-fr-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-projection-ram-binding
 (implies (and (member-equal bank *ts-fr-banks*) (booleanp high)) (equal (svex-eval (ts-fr-ram bank high) (ts-qn-env p prior))
                (svex-env-lookup (s14-public-register-key (ts-fr-path bank high "ram_MEM")) prior)))
 :hints (("Goal" :cases (high) :use ((:instance ts-fr-old-register-lookup (path (ts-fr-path bank high "ram_MEM"))))
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) ts-fr-ram (:e ts-fr-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-actual-clock-transports-register
  (implies (and (ts-qn-bits-p p) (ts-head-weight-path-compatible-p path))
   (equal (svex-eval (ts-add-reg path nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-add-reg path t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-fr-old-register-lookup (p q) (prior (ts-row-state-after prior p)))
       (:instance ts-row-state-form-denotes-actual-observed-clock (name path) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-add-reg ts-row-state-after (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-projection-read-register-follows-the-clock
 (implies (and (member-equal bank *ts-fr-banks*) (booleanp high) (ts-qn-bits-p p))
   (equal (svex-eval (ts-fr-q bank high nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-fr-q bank high t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (high) :use ((:instance ts-fr-actual-clock-transports-register (path (ts-fr-path bank high "bp_reg_sync"))))
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) ts-fr-q (:e ts-fr-path) (:e ts-head-weight-path-compatible-p) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-two-clocks-deliver-the-original-plane
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (member-equal bank *ts-fr-banks*) (booleanp high) (ts-qn-bits-p p) (ts-qn-bits-p q)
       (ts-fr-clock-p pc bank 0 row read) (ts-fr-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-q bank high nil) issue) (4vec-concat 32 (ts-fr-plane-word bank high row prior) 0))))
 :hints (("Goal" :use (
       ts-fr-projection-read-register-follows-the-clock
       (:instance ts-fr-projection-read-register-follows-the-clock (p q) (q r) (prior (ts-row-state-after prior p)))
       (:instance ts-fr-a-qualified-read-loads-the-addressed-projection-plane (env (ts-qn-env p prior)))
       (:instance ts-fr-a-qualified-hold-keeps-the-projection-output (env (ts-factor-rising-env p q prior))))
    :in-theory (union-theories '(ts-fr-clock-p ts-fr-plane-word ts-fr-projection-ram-binding ts-factor-rising-env)
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fr-word (bank row prior) (ts-addr-pack (ts-fr-plane-word bank nil row prior) (ts-fr-plane-word bank t row prior)))
(defun ts-fr-output (bank)
 (svex-call 'concat (list 32 (ts-launch-word 32 (ts-fr-path bank nil "bp_reg_sync") nil)
                           (ts-launch-word 8 (ts-fr-path bank t "bp_reg_sync") nil))))
(local (defthmd ts-fr-routed-output-packs-the-two-read-planes
 (equal (svex-eval (ts-fr-output bank) env) (ts-addr-pack (svex-eval (ts-fr-q bank nil nil) env) (svex-eval (ts-fr-q bank t nil) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-fr-output ts-fr-q ts-add-reg ts-launch-word ts-addr-pack s14-public-limit-term
         ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-fr-pack-ignores-word-frames
 (equal (ts-addr-pack (4vec-concat 32 lo 0) (4vec-concat 32 hi 0)) (ts-addr-pack lo hi))))
(defthmd ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row
 (let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-fr-clock-p pc bank 0 row read) (ts-fr-clock-p pc bank 1 row hold))
    (equal (svex-eval (ts-fr-output bank) issue) (ts-fr-word bank row prior))))
 :hints (("Goal" :use ((:instance ts-fr-two-clocks-deliver-the-original-plane (high t))
                          (:instance ts-fr-two-clocks-deliver-the-original-plane (high nil)))
    :in-theory (union-theories '(ts-fr-clock-p ts-fr-word ts-fr-routed-output-packs-the-two-read-planes ts-fr-pack-ignores-word-frames
      (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-fr-weight-bank (pc)
 (case pc (11 :q) (15 :k) (19 :v) (68 :gate) (72 :up) (otherwise :out)))
(defun ts-fr-read-p (pc bank row read hold prior)
 (and (ts-qn-bits-p read) (ts-qn-bits-p hold)
      (ts-fr-clock-p pc bank 0 row (ts-qn-env read prior)) (ts-fr-clock-p pc bank 1 row (ts-factor-rising-env read hold prior))))
(local (defthmd ts-fr-weight-ports-are-the-actual-joined-memory-registers
 (implies (member-equal pc '(11 15 19 54 68 72 85)) (equal (ts-mw-accumulator-input pc) (ts-fr-output (ts-fr-weight-bank pc))))
 :hints (("Goal" :in-theory (enable ts-mw-accumulator-input ts-fr-output ts-fr-weight-bank ts-fr-path ts-fr-bank-name ts-mw-bank member-equal)))))
(defthmd ts-fr-all-seven-trained-projection-macs-fetch-the-original-accumulator
 (let* ((bank (ts-fr-weight-bank pc)) (issue (ts-factor-rising-env hold next (ts-row-state-after prior read))))
 (implies (and (member-equal pc '(11 15 19 54 68 72 85)) (ts-fr-read-p pc bank row read hold prior))
   (equal (svex-eval (ts-mw-accumulator-input pc) issue) (ts-fr-word bank row prior))))
 :hints (("Goal" :use ((:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row
         (bank (ts-fr-weight-bank pc)) (p read) (q hold) (r next)))
    :in-theory (union-theories '(ts-fr-read-p ts-fr-weight-ports-are-the-actual-joined-memory-registers) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fr-scale-gets-a-projection-word
 (implies (member-equal pc '(12 16 20 55 69 73 86)) (and (not (equal pc 82)) (member-equal (1- pc) '(11 15 19 54 68 72 85))))
 :hints (("Goal" :in-theory (enable member-equal)))))
(local (defthmd ts-fr-physical-signed-operand
 (implies (unsigned-byte-p 40 (svex-eval form env))
   (equal (svex-eval (s14-public-limit-term 64 (svex-call 'signx (list 40 form))) env) (ts-pd-input-word (svex-eval form env))))
 :hints (("Goal" :in-theory (enable ts-pd-input-word s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-sign-ext 4vec-concat)))))
(defthmd ts-fr-every-trained-scaling-division-fetches-its-signed-numerator-from-the-original-row
 (let* ((bank (ts-fr-weight-bank (1- pc))) (word (ts-fr-word bank row prior))
        (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
  (implies (and (member-equal pc '(12 16 20 55 69 73 86)) (ts-fr-read-p pc bank row read hold prior) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-fd-numerator pc) env) (ts-pd-input-word word))))
 :hints (("Goal" :use (ts-fr-scale-gets-a-projection-word
      (:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row (bank (ts-fr-weight-bank (1- pc))) (p read) (q hold) (r issue)))
  :in-theory (union-theories '(ts-fr-read-p ts-fd-numerator ts-fr-weight-ports-are-the-actual-joined-memory-registers
      ts-fr-physical-signed-operand ts-pr-fetch-state ts-factor-rising-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fr-projection-operand-range
 (implies (and (member-equal pc '(12 16 20 55 69 73 86)) (unsigned-byte-p 40 raw) (equal (svex-eval (ts-fd-numerator pc) env) (ts-pd-input-word raw)))
    (and (ts-fd-operands-p pc env) (equal (svex-eval (ts-fd-denominator pc) env) (if (member-equal pc '(12 16)) 256 512))))
 :hints (("Goal" :in-theory (union-theories '(ts-fd-operands-p ts-fd-denominator ts-pd-input-word bitops::unsigned-byte-p-of-loghead
    ts-row-eval-of-integer member-equal car-cons cdr-cons (:e posp) (:e nfix) (:e integerp) (:e unsigned-byte-p)
    (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fr-window-after
 (let* ((issued (ts-row-state-after prior issue)) (last (ts-row-replay digits issued))
        (answered (ts-row-state-after last terminal)) (retiring (ts-row-replay held answered)))
  (equal (ts-row-replay (ts-qn-window-pins issue digits terminal held store) prior) (ts-row-state-after retiring store)))
 :hints (("Goal" :expand ((:free (a b st) (ts-row-replay (cons a b) st)) (:free (st) (ts-row-replay nil st)))
   :in-theory (union-theories '(ts-qn-window-pins ts-head-logit-replay-of-appended-history endp car-cons cdr-cons
                       (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-fr-sign-extend-the-original
 (equal (logext 64 (ts-pd-input-word raw)) (logext 40 raw))))
(local (defthmd ts-fr-reference-word
 (equal (acl2::tp-value :div (list (list :immediate (logext 64 (ts-pd-input-word raw))) (list :immediate d)))
        (acl2::s14-m1-op :div (logext 40 raw) d 0))
 :hints (("Goal" :in-theory (e/d (acl2::s14-m1-op acl2::tp-value ts-fr-sign-extend-the-original)
      (ts-pd-input-word logext round)) :do-not-induct t))))
(defthmd ts-fr-the-seven-projection-dividers-store-the-rounded-original-accumulator
 (let* ((bank (ts-fr-weight-bank (1- pc))) (raw (ts-fr-word bank row prior)) (d (if (member-equal pc '(12 16)) 256 512))
     (start (ts-pr-fetch-state read hold prior)) (after (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start))
     (written (svex-eval (ts-fd-dest pc nil) (ts-qn-env next after))))
  (implies (and (member-equal pc '(12 16 20 55 69 73 86)) (ts-fr-read-p pc bank row read hold prior)
       (unsigned-byte-p 40 raw) (ts-fd-window-p pc issue digits terminal held store start))
     (and (equal written (s14-div-result-word (ts-pd-input-word raw) d)) (unsigned-byte-p 64 written)
          (equal (logext 64 written) (acl2::s14-m1-op :div (logext 40 raw) d 0)))))
 :hints (("Goal" :use (ts-fr-every-trained-scaling-division-fetches-its-signed-numerator-from-the-original-row
    (:instance ts-fr-projection-operand-range (raw (ts-fr-word (ts-fr-weight-bank (1- pc)) row prior)) (env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
    (:instance ts-fd-the-seven-projection-divisions-and-swiglu-division-write-the-reference-quotient (prior (ts-pr-fetch-state read hold prior)) (future next)))
    :in-theory (union-theories '(ts-fr-window-after ts-fr-reference-word) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-fr-feed-forward-physical-bank-is-the-input-bank
 (implies (member-equal pc '(69 73)) (equal (ts-fr-word (ts-fr-weight-bank (1- pc)) row prior)
       (ts-gw-word (ts-fc-gate-bank-p (1+ pc)) row prior)))
 :hints (("Goal" :in-theory (enable ts-fr-word ts-fr-plane-word ts-gw-word ts-gw-plane ts-fr-path ts-gw-path
    ts-fr-weight-bank ts-fr-bank-name ts-fc-gate-bank-p member-equal)))))
(local (fgl::def-fgl-thm ts-fr-model-scale-of-signed-input
 (equal (ts-fd-model-div (ts-pd-input-word raw) 512) (ts-pd-model-scale raw))
 :hints (("Goal" :in-theory (e/d (ts-fd-model-div ts-pd-model-scale ts-fr-sign-extend-the-original)
                                   (ts-pd-input-word logext acl2::s14-m1-op)))) :rule-classes nil))
(defthmd ts-fr-the-gate-and-up-scaling-writes-come-from-the-original-physical-accumulator
 (let* ((bank (ts-fr-weight-bank (1- pc))) (gatep (ts-fc-gate-bank-p (1+ pc)))
        (raw (ts-gw-word gatep row prior)) (start (ts-pr-fetch-state read hold prior))
        (scaled (ts-row-replay (ts-qn-window-pins issue digits terminal held store) start)) (after (ts-mp-state-at 8 clips scaled)))
  (implies (and (member-equal pc '(69 73)) (unsigned-byte-p 40 raw) (ts-fr-read-p pc bank row read hold prior)
       (ts-fd-window-p pc issue digits terminal held store start) (ts-fc-window-p 8 (1+ pc) row clips scaled) (unsigned-byte-p 9 probe))
   (equal (ts-gw-word gatep probe after)
     (if (equal probe row) (loghead 40 (ts-pd-model-clip (ts-pd-model-scale raw))) (ts-gw-word gatep probe scaled)))))
 :hints (("Goal" :use (ts-fr-feed-forward-physical-bank-is-the-input-bank ts-fr-every-trained-scaling-division-fetches-its-signed-numerator-from-the-original-row
      (:instance ts-fr-projection-operand-range (env (ts-qn-env issue (ts-pr-fetch-state read hold prior)))
       (raw (ts-fr-word (ts-fr-weight-bank (1- pc)) row prior)))
      (:instance ts-fd-feed-forward-division-and-clipping-write-the-model-integer (prior (ts-pr-fetch-state read hold prior)))
      (:instance ts-fr-model-scale-of-signed-input (raw (ts-fr-word (ts-fr-weight-bank (1- pc)) row prior))))
    :in-theory (union-theories '(member-equal car-cons cdr-cons
          (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fr-both-swiglu-ports-are-the-written-banks
 (and (equal (ts-fr-word :gate row prior) (ts-gw-word t row prior)) (equal (ts-fr-word :up row prior) (ts-gw-word nil row prior)))
 :hints (("Goal" :in-theory (enable ts-fr-word ts-fr-plane-word ts-gw-word ts-gw-plane ts-fr-path ts-gw-path ts-fr-bank-name)))))
(defthmd ts-fr-the-swiglu-product-reads-its-two-original-physical-operands
 (let ((env (ts-qn-env issue (ts-pr-fetch-state read hold prior))))
 (implies (and (ts-fr-read-p 78 :gate row read hold prior) (ts-fr-read-p 78 :up row read hold prior))
    (and (equal (svex-eval (ts-fr-output :gate) env) (ts-gw-word t row prior))
         (equal (svex-eval (ts-fr-output :up) env) (ts-gw-word nil row prior)))))
 :hints (("Goal" :use ((:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row (pc 78) (bank :gate) (p read) (q hold) (r issue))
       (:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row (pc 78) (bank :up) (p read) (q hold) (r issue)))
   :in-theory (union-theories '(ts-fr-both-swiglu-ports-are-the-written-banks ts-fr-read-p ts-pr-fetch-state ts-factor-rising-env)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
