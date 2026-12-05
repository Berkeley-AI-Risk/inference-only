; Bind every query, key and value memory write, including rotary destinations, to the mapped storage on each live clock.
(in-package "SV")
(include-book "fitted-trained-tape-to-first-query-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-qa-banks* '(:q :k :v))
(defun ts-qa-path (bank high) (ts-fr-path bank high "ram_MEM"))
(defun ts-qa-raw (bank high next) (ts-add-reg (ts-qa-path bank high) next))
(defun ts-qa-selector (bank high) (ts-head-activation-argument 1 (ts-qa-raw bank high t)))
(defun ts-qa-enable (bank high) (ts-head-activation-argument 0 (ts-qa-selector bank high)))
(defun ts-qa-base (bank high) (ts-head-activation-argument 0
     (ts-head-activation-write-shift 24 (ts-head-activation-argument 1 (ts-qa-selector bank high)))))
(defun ts-qa-expected (bank high)
 (let* ((old (ts-qa-raw bank high nil))
        (updated (ts-row-install-lanes 32 (ts-qa-base bank high) (ts-ow-data high) old)))
   (svex-rewrite-top (svex-call 'concat (list 16384 (svex-call '?* (list (ts-qa-enable bank high) updated old)) 0)))))
(defun ts-qa-pair (bank high) (list (ts-qa-raw bank high t) (ts-qa-expected bank high)))
(local (defun ts-qa-prove-port (bank high name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((pair (ts-qa-pair bank high)) (leaves (ts-row-form-leaves 50 (car pair) (cadr pair)))
      (- (cw "Comparing ~x0 write leaves for bank=~x1, upper plane=~x2.~%" (len leaves) bank high))
      (proofs (ts-row-form-leaf-certificates leaves)))
 (value `(defthmd ,name
   (equal (svex-eval (car (ts-qa-pair ,bank ,high)) env) (svex-eval (cadr (ts-qa-pair ,bank ,high)) env))
   :hints (("Goal" :use ((:instance ts-row-form-certificates-entail-edge-equivalence (fuel 50)
       (a (car (ts-qa-pair ,bank ,high))) (b (cadr (ts-qa-pair ,bank ,high))) (proofs ',proofs)))
      :in-theory (union-theories '((:e ts-qa-pair) (:e car) (:e cdr) (:e ts-row-form-leaf-certificates-ok)
         (:e ts-row-form-leaves)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))))
(make-event (ts-qa-prove-port :q nil 'ts-qa-q-low state))
(make-event (ts-qa-prove-port :q t 'ts-qa-q-high state))
(make-event (ts-qa-prove-port :k nil 'ts-qa-k-low state))
(make-event (ts-qa-prove-port :k t 'ts-qa-k-high state))
(make-event (ts-qa-prove-port :v nil 'ts-qa-v-low state))
(make-event (ts-qa-prove-port :v t 'ts-qa-v-high state))

(defun ts-qa-writers (bank) (case bank (:q '(10 11 13 28 29)) (:k '(14 15 17 36 37)) (otherwise '(18 19 21))))
(defun ts-qa-row-form (bank)
 (let* ((row (ts-gain-row)) (pc (ts-launch-observe :pc))
        (even (if (eq bank :q) 28 36)) (odd (1+ even))
        (selected (if (eq bank :v) row
           (ts-slow-select (m5d-vg-test '=== pc even) (svex-call 'concat (list 1 0 row))
           (ts-slow-select (m5d-vg-test '=== pc odd) (svex-call 'concat (list 1 1 row)) row)))))
   (s14-public-limit-term (ts-fr-width bank) selected)))
(defun ts-qa-live ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1) (m5d-vg-test '=== (ts-launch-observe :fault) 0)
    (m5d-vg-test '=== (ts-control-cancel-form) 0) (ts-head-clock-sized 8 (ts-launch-observe :pc))
    (ts-head-clock-sized 7 (ts-launch-observe :age)) (ts-head-clock-sized 10 (ts-gain-row)))))
(defun ts-qa-strobe (bank) (m5d-vg-all (list (ts-gm-sites (ts-qa-writers bank)) (m5d-vg-test '=== (ts-launch-observe :age) 7))))
(defun ts-qa-port (bank addr actual)
 (ts-qd-selected (if addr (m5d-vg-all (list (ts-qa-live) (ts-qa-strobe bank))) (ts-qa-live))
    (if addr (if actual (ts-qa-base bank nil) (svex-call 'concat (list 5 0 (ts-qa-row-form bank))))
      (if actual (ts-qa-enable bank nil) (ts-qa-strobe bank)))))
(ts-factor-compare (ts-qa-port :q nil t) (ts-qa-port :q nil nil) ts-qa-q-strobe)
(ts-factor-compare (ts-qa-port :q t t) (ts-qa-port :q t nil) ts-qa-q-address)
(ts-factor-compare (ts-qa-port :k nil t) (ts-qa-port :k nil nil) ts-qa-k-strobe)
(ts-factor-compare (ts-qa-port :k t t) (ts-qa-port :k t nil) ts-qa-k-address)
(ts-factor-compare (ts-qa-port :v nil t) (ts-qa-port :v nil nil) ts-qa-v-strobe)
(ts-factor-compare (ts-qa-port :v t t) (ts-qa-port :v t nil) ts-qa-v-address)

(local (defthmd ts-qa-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-qa-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-qa-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-qa-known-equality ts-qa-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-qa-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(defun ts-qa-clock-p (env)
 (and (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0) (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
      (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env)) (unsigned-byte-p 10 (svex-eval (ts-gain-row) env))))
(local (defthmd ts-qa-live-on (implies (ts-qa-clock-p env) (equal (svex-eval (ts-qa-live) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-clock-p ts-qa-live ts-qa-known-equality ts-qa-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
   (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))
(defun ts-qa-write-p (bank env)
 (and (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-qa-writers bank)) (equal (svex-eval (ts-launch-observe :age) env) 7)))
(local (defthmd ts-qa-strobe-value
 (equal (svex-eval (ts-qa-strobe bank) env) (if (ts-qa-write-p bank env) 1 0))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-write-p ts-qa-strobe ts-qa-writers ts-qa-sites-equality
     ts-qa-known-equality ts-qa-eval-bitand m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e integer-listp)
     (:e integerp) (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-guard-on-write
 (implies (and (ts-qa-clock-p env) (ts-qa-write-p bank env))
   (equal (svex-eval (m5d-vg-all (list (ts-qa-live) (ts-qa-strobe bank))) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-live-on ts-qa-strobe-value ts-qa-eval-bitand
     m5d-vg-all ts-row-eval-of-integer (:e integerp) endp car-cons cdr-cons (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))
(local (defthmd ts-qa-unique-ports
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp high))
  (and (equal (ts-qa-enable bank high) (ts-qa-enable bank nil)) (equal (ts-qa-base bank high) (ts-qa-base bank nil))))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e ts-qa-enable) (:e ts-qa-base)
     (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-qa-all-ports
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp addr))
  (equal (svex-eval (ts-qa-port bank addr t) env) (svex-eval (ts-qa-port bank addr nil) env)))
 :hints (("Goal" :cases (addr) :use (ts-qa-q-address ts-qa-q-strobe ts-qa-k-address ts-qa-k-strobe ts-qa-v-address ts-qa-v-strobe)
  :in-theory (union-theories '(member-equal booleanp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-port-values
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp high) (ts-qa-clock-p env))
  (and (equal (svex-eval (ts-qa-enable bank high) env) (if (ts-qa-write-p bank env) 1 0))
       (implies (ts-qa-write-p bank env)
         (equal (svex-eval (ts-qa-base bank high) env) (svex-eval (svex-call 'concat (list 5 0 (ts-qa-row-form bank))) env)))))
 :hints (("Goal" :use (ts-qa-live-on ts-qa-guard-on-write ts-qa-strobe-value ts-qa-unique-ports
       (:instance ts-qa-all-ports (addr t)) (:instance ts-qa-all-ports (addr nil))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-qa-live)) (rhs (ts-qa-enable bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-qa-live)) (rhs (ts-qa-strobe bank)))
       (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-all (list (ts-qa-live) (ts-qa-strobe bank)))) (rhs (ts-qa-base bank nil)))
       (:instance ts-probability-true-guard-selects-the-expression (en (m5d-vg-all (list (ts-qa-live) (ts-qa-strobe bank))))
           (rhs (svex-call 'concat (list 5 0 (ts-qa-row-form bank))))))
  :in-theory (union-theories '(ts-qa-port ts-qd-selected (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qa-eval-select
 (equal (svex-eval (ts-slow-select a b c) env) (4vec-? (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (ts-slow-select svex-eval svexlist-eval svex-apply) (4vec-?))))))
(local (defthmd ts-qa-selected-one-or-zero
 (and (equal (4vec-? 1 a b) (4vec-fix a)) (equal (4vec-? 0 a b) (4vec-fix b)))
 :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))

(defun ts-qa-destination (bank pc row)
 (loghead (ts-fr-width bank)
    (if (eq bank :v) row
     (let ((even (if (eq bank :q) 28 36)))
      (cond ((equal pc even) (logapp 1 0 row)) ((equal pc (1+ even)) (logapp 1 1 row)) (t row))))))
(local (defthmd ts-qa-destination-is-in-range
 (implies (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 (ts-qa-destination bank pc row)))
 :hints (("Goal" :in-theory (enable ts-qa-destination ts-fr-width member-equal)))))
(local (defthmd ts-qa-row-value
 (let ((pc (svex-eval (ts-launch-observe :pc) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (member-equal bank *ts-qa-banks*) (unsigned-byte-p 10 row))
   (equal (svex-eval (ts-qa-row-form bank) env) (ts-qa-destination bank pc row))))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-row-form ts-qa-destination ts-fr-width member-equal car-cons cdr-cons
    ts-qa-known-equality ts-qa-eval-select ts-qa-selected-one-or-zero ts-rng-concat-on-integers ts-row-eval-of-integer
    ts-rng-width-on-an-integer 4vec-fix 4vec-p-when-integerp (:t logapp) unsigned-byte-p integer-range-p
    (:e integerp) (:e natp) (:e equal) (:e binary-+) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qa-the-query-key-and-value-ports-write-at-the-authorized-retirements-and-rotary-destinations
 (let* ((pc (svex-eval (ts-launch-observe :pc) env)) (row (svex-eval (ts-gain-row) env)) (dest (ts-qa-destination bank pc row)))
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp high) (ts-qa-clock-p env))
  (and (equal (svex-eval (ts-qa-enable bank high) env) (if (ts-qa-write-p bank env) 1 0))
       (implies (ts-qa-write-p bank env) (equal (svex-eval (ts-qa-base bank high) env) (* 32 dest))))))
 :hints (("Goal" :use (ts-qa-port-values ts-qa-row-value (:instance ts-qa-destination-is-in-range
    (pc (svex-eval (ts-launch-observe :pc) env)) (row (svex-eval (ts-gain-row) env))))
  :in-theory (union-theories '(ts-qa-clock-p ts-row-eval-constant-width-concat ts-sampler-row-base-numerical-value ts-row-eval-of-integer
    (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-qa-plane-ignores-upper-framing
  (implies (unsigned-byte-p 9 row)
   (equal (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word 0)) (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-qa-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-ram-binding
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp high)) (equal (svex-eval (ts-qa-raw bank high nil) (ts-qn-env p prior))
       (svex-env-lookup (s14-public-register-key (ts-qa-path bank high)) prior)))
 :hints (("Goal" :cases (high (equal bank :q) (equal bank :k)) :use ((:instance ts-qa-old-register-lookup (path (ts-qa-path bank high))))
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e endp) (:e consp) (:e car) (:e cdr) ts-qa-raw (:e ts-qa-path) (:e ts-head-weight-path-compatible-p) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-bank-update
 (let ((en (svex-eval (ts-qa-enable bank high) env)) (old (ts-qa-raw bank high nil)))
  (implies (and (member-equal bank *ts-qa-banks*) (booleanp high) (bitp en)) (equal (svex-eval (ts-qa-raw bank high t) env)
   (4vec-concat 16384 (if (equal en 1) (svex-eval (ts-row-install-lanes 32 (ts-qa-base bank high) (ts-ow-data high) old) env)
                              (svex-eval old env)) 0))))
 :hints (("Goal" :cases (high (equal bank :q) (equal bank :k)) :use (ts-qa-q-low ts-qa-q-high ts-qa-k-low ts-qa-k-high ts-qa-v-low ts-qa-v-high)
  :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons (:e endp) (:e consp) (:e car) (:e cdr) ts-qa-pair ts-qa-expected svex-rewrite-top-correct ts-row-eval-constant-width-concat
       ts-row-eval-enabled-expression ts-row-eval-of-integer (:e natp) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-eval-slice
 (implies (and (natp start) (natp width))
  (equal (svex-eval (svex-call 'partsel (list start width form)) env) (4vec-part-select start width (svex-eval form env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-qa-bus-slice-value
 (implies (booleanp high)
  (equal (svex-eval (ts-ow-plane-bus high) env)
    (4vec-part-select (if high 32 0) (if high 8 32) (svex-eval (ts-head-score-word-form "head_score" 40) env))))
 :hints (("Goal" :cases (high) :use (ts-ow-low-plane-is-the-low-result-slice ts-ow-high-plane-is-the-high-result-slice)
   :in-theory (union-theories '(booleanp ts-ow-bus-slice ts-row-eval-of-integer ts-qa-eval-slice
    (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qa-thirty-two-data-inputs
 (implies (booleanp high) (equal (len (ts-ow-data high)) 32))
 :hints (("Goal" :cases (high) :in-theory (union-theories '(booleanp (:e ts-ow-data) (:e len) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qa-framed-next-word
 (implies (and (unsigned-byte-p 9 probe) (equal next (4vec-concat 16384 word 0)))
   (equal (4vec-concat 32 (4vec-part-select (* 32 probe) 32 next) 0)
          (4vec-concat 32 (4vec-part-select (* 32 probe) 32 word) 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-plane-ignores-upper-framing) (theory 'minimal-theory))))))

(local (defthmd ts-qa-plane-on-the-real-edge
 (let* ((env (ts-qn-env p prior)) (word (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (row (ts-qa-destination bank (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-gain-row) env))))
  (implies (and (member-equal bank *ts-qa-banks*) (booleanp high) (unsigned-byte-p 9 probe) (ts-qn-bits-p p) (ts-qa-clock-p env))
   (equal (4vec-concat 32 (ts-fr-plane-word bank high probe (ts-row-state-after prior p)) 0)
    (4vec-concat 32 (if (and (ts-qa-write-p bank env) (equal row probe))
         (4vec-part-select (if high 32 0) (if high 8 32) word) (ts-fr-plane-word bank high probe prior)) 0))))
 :hints (("Goal" :use ((:instance ts-qa-the-query-key-and-value-ports-write-at-the-authorized-retirements-and-rotary-destinations (env (ts-qn-env p prior)))
      (:instance ts-qa-bank-update (env (ts-qn-env p prior))) ts-qa-ram-binding ts-qa-thirty-two-data-inputs
      (:instance ts-qa-destination-is-in-range (pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))) (row (svex-eval (ts-gain-row) (ts-qn-env p prior))))
      (:instance ts-qa-framed-next-word (next (svex-eval (ts-qa-raw bank high t) (ts-qn-env p prior)))
            (word (svex-eval (ts-row-install-lanes 32 (ts-qa-base bank high) (ts-ow-data high) (ts-qa-raw bank high nil)) (ts-qn-env p prior))))
      (:instance ts-qa-framed-next-word (next (svex-eval (ts-qa-raw bank high t) (ts-qn-env p prior)))
            (word (svex-eval (ts-qa-raw bank high nil) (ts-qn-env p prior))))
      (:instance ts-qa-bus-slice-value (env (ts-qn-env p prior)))
      (:instance ts-gw-a-thirty-two-lane-write-replaces-just-the-addressed-word (env (ts-qn-env p prior))
          (row (ts-qa-destination bank (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) (svex-eval (ts-gain-row) (ts-qn-env p prior))))
          (base (ts-qa-base bank high)) (lanes (ts-ow-data high)) (old (ts-qa-raw bank high nil)))
      (:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-qa-path bank high)) (rst (car p)) (rx (cadr p))))
    :cases ((ts-qa-write-p bank (ts-qn-env p prior)) (equal probe (ts-qa-destination bank (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))
             (svex-eval (ts-gain-row) (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-qn-bits-p ts-fr-plane-word ts-qa-raw ts-qa-path ts-qn-env ts-add-reg ts-row-state-after
      ts-qa-plane-ignores-upper-framing ts-ow-plane-bus svex-rewrite-top-correct (:e bitp) (:e equal) car-cons cdr-cons)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-qa-pack-ignores-both-physical-frames
 (equal (ts-addr-pack (4vec-concat 32 lo 0) (4vec-concat 32 hi 0)) (ts-addr-pack lo hi)) :rule-classes nil))
(local (fgl::def-fgl-thm ts-qa-packing-the-store-bus-recovers-all-forty-bits
 (equal (ts-addr-pack (4vec-part-select 0 32 data) (4vec-part-select 32 8 data)) (4vec-concat 40 data 0)) :rule-classes nil))
(defthmd ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result
 (let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (row (ts-qa-destination bank (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-gain-row) env)))
        (store (and (ts-qa-write-p bank env) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (member-equal bank *ts-qa-banks*) (ts-qa-clock-p env) (unsigned-byte-p 9 probe))
     (equal (ts-fr-word bank probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use ((:instance ts-qa-plane-on-the-real-edge (high t)) (:instance ts-qa-plane-on-the-real-edge (high nil))
       (:instance ts-qa-pack-ignores-both-physical-frames (lo (ts-fr-plane-word bank nil probe (ts-row-state-after prior p)))
            (hi (ts-fr-plane-word bank t probe (ts-row-state-after prior p))))
       (:instance ts-qa-pack-ignores-both-physical-frames (lo (ts-fr-plane-word bank nil probe prior)) (hi (ts-fr-plane-word bank t probe prior)))
       (:instance ts-qa-pack-ignores-both-physical-frames (lo (4vec-part-select 0 32 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior))))
          (hi (4vec-part-select 32 8 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
       (:instance ts-qa-packing-the-store-bus-recovers-all-forty-bits (data (svex-eval (ts-head-score-word-form "head_score" 40) (ts-qn-env p prior)))))
    :cases ((and (ts-qa-write-p bank (ts-qn-env p prior)) (equal probe (ts-qa-destination bank
       (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) (svex-eval (ts-gain-row) (ts-qn-env p prior))))))
    :in-theory (union-theories '(ts-fr-word (:e booleanp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


; Classify all other instructions, including the intervening SwiGLU operations.
