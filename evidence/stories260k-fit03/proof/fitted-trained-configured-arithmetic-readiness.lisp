; Bind arithmetic readiness to configured startup and the checked idle and cancel edges.
(in-package "SV")
(include-book "fitted-trained-passive-cache-retention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(local (defthmd ts-kpage-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))


(defun ts-runidle-cancel () (m5d-vg-test '=== (ts-control-cancel-form) 1))
(defun ts-runidle-lut-checked (field actual)
 (ts-qd-selected (ts-runidle-cancel)
  (if actual (ts-dual-lut-result field) (if (member-equal field '(:valid :range)) 0 -1))))
(ts-factor-compare (ts-runidle-lut-checked :valid t) (ts-runidle-lut-checked :valid nil)
                   ts-runidle-cancel-clears-exponential-valid)
(ts-factor-compare (ts-runidle-lut-checked :range t) (ts-runidle-lut-checked :range nil)
                   ts-runidle-cancel-clears-exponential-range)
(defun ts-runidle-lut-type-guard ()
 (m5d-vg-all
   (list (ts-runidle-cancel)
       (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" nil))
       (ts-head-clock-sized 31 (ts-engine-lut-high-word 0)))))
(defun ts-runidle-cancelled-lut-type (field actual)
 (ts-qd-selected (ts-runidle-lut-type-guard) (if actual (ts-dual-lut-result field) -1)))
(ts-factor-compare (ts-runidle-cancelled-lut-type :endpoint t) (ts-runidle-cancelled-lut-type :endpoint nil)
                   ts-runidle-cancel-preserves-defined-exponential-endpoint)
(ts-factor-compare (ts-runidle-cancelled-lut-type :payload t) (ts-runidle-cancelled-lut-type :payload nil)
                   ts-runidle-cancel-preserves-defined-exponential-payload)

(defun ts-runidle-cursor-checked-lookup-guard ()
  (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 0)
     (m5d-vg-test '=== (ts-launch-observe :fault) 0)
     (ts-head-clock-sized 8 (ts-launch-observe :pc))
     (ts-head-clock-sized 7 (ts-launch-observe :age))
     (ts-head-clock-sized 1 (ts-control-cancel-form))
     (m5d-vg-test '=== (ts-exp-field "exp_valid" nil) 0)
     (m5d-vg-test '=== (ts-exp-field "exp_range" nil) 0)
     (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" nil))
     (ts-head-clock-sized 31 (ts-engine-lut-high-word 0)))))
(defun ts-runidle-cursor-checked-lut (field actual)
 (ts-qd-selected (ts-runidle-cursor-checked-lookup-guard)
   (if actual (ts-dual-lut-result field) (if (member-equal field '(:valid :range)) 0 -1))))
(ts-factor-compare (ts-runidle-cursor-checked-lut :valid t) (ts-runidle-cursor-checked-lut :valid nil)
                   ts-runidle-a-typed-passive-core-keeps-exponential-valid-low)
(ts-factor-compare (ts-runidle-cursor-checked-lut :range t) (ts-runidle-cursor-checked-lut :range nil)
                   ts-runidle-a-typed-passive-core-keeps-exponential-range-low)
(ts-factor-compare (ts-runidle-cursor-checked-lut :endpoint t) (ts-runidle-cursor-checked-lut :endpoint nil)
                   ts-runidle-a-typed-passive-core-keeps-exponential-endpoint-defined)
(ts-factor-compare (ts-runidle-cursor-checked-lut :payload t) (ts-runidle-cursor-checked-lut :payload nil)
                   ts-runidle-a-typed-passive-core-keeps-exponential-payload-defined)

(local (defthmd ts-runidle-cold-assignment-is-integer-for-a-fitted-key
 (implies (and (svar-p key) (member-equal key keys))
   (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
 :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
   :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p 4vec-p-when-integerp)))))

(defun ts-runidle-lut-data-path (bank)
 (list* "core" "exponential"
       (concatenate 'string "value_mem_value_mem_0_" (str::natstr bank) "_s") "bp_reg_sync"))
(defun ts-runidle-configured-path-p (path)
 (and (ts-head-weight-path-compatible-p path)
      (member-equal (s14-public-register-key path) (svex-alist-keys (car (ts-machine-tables))))))

(local (defthmd ts-runidle-configured-fitted-register-is-a-sized-word
 (implies (and (ts-runidle-configured-path-p path) (natp width))
   (unsigned-byte-p width (svex-eval (ts-launch-word width path nil) (ts-qn-env p (ts-machine-cold powerup)))))
 :hints (("Goal" :use (
     (:instance ts-kpage-old-register-lookup (prior (ts-machine-cold powerup)))
     (:instance ts-runidle-cold-assignment-is-integer-for-a-fitted-key
        (key (s14-public-register-key path)) (keys (svex-alist-keys (car (ts-machine-tables)))))
     (:instance bitops::unsigned-byte-p-of-loghead (size1 width) (size width)
        (i (svex-env-lookup (s14-public-register-key path) (ts-machine-cold powerup))))
     (:instance ts-rng-concat-on-integers
        (a (ts-add-reg path nil)) (b 0) (env (ts-qn-env p (ts-machine-cold powerup)))))
   :in-theory (union-theories '(ts-machine-cold ts-runidle-configured-path-p ts-head-weight-path-compatible-p
     ts-launch-word ts-add-reg s14-public-limit-term ts-row-eval-of-integer bitops::logapp-of-j-0
     acl2::nfix-when-natp (:compound-recognizer acl2::natp-compound-recognizer) (:e natp) (:e <) (:e integerp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-exponential-endpoint-configures-as-a-single-bit
 (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" nil) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
           (width 1) (path '("core" . "endpoint_select_q"))))
   :in-theory (union-theories '(ts-exp-field (:e ts-runidle-configured-path-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-joining-sized-registers-types-the-packed-word
 (implies (and (natp width) (natp high-width)
          (unsigned-byte-p width (svex-eval a env))
          (unsigned-byte-p high-width (svex-eval b env)))
   (unsigned-byte-p (+ width high-width) (svex-eval (svex-call 'concat (list width a b)) env)))
 :hints (("Goal" :use (ts-rng-concat-on-integers
    (:instance bitops::unsigned-byte-p-of-logapp
         (size1 (+ width high-width)) (size width) (i (svex-eval a env)) (j (svex-eval b env))))
    :in-theory (union-theories '(natp unsigned-byte-p integer-range-p acl2::nfix-when-natp acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
          acl2::inverse-of-+ acl2::unicity-of-0 fix-of-number
          (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-0
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 0 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 0))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-1
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 1 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 1))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-2
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 2 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 2))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-3
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 3 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 3))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-4
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 4 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 4))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-5
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 5 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 5))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-6
 (unsigned-byte-p 4 (svex-eval (ts-engine-lut-bank 6 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 4) (path (ts-runidle-lut-data-path 6))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-bank-7
 (unsigned-byte-p 3 (svex-eval (ts-engine-lut-bank 7 3) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use ((:instance ts-runidle-configured-fitted-register-is-a-sized-word
          (width 3) (path (ts-runidle-lut-data-path 7))))
  :in-theory (union-theories '(ts-engine-lut-bank (:e ts-runidle-lut-data-path) (:e ts-runidle-configured-path-p)
    (:e str::natstr) (:e string-append) (:e string-append-lst) (:e cons) (:e natp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-6
 (unsigned-byte-p 7 (svex-eval (ts-engine-lut-high-word 6) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-6 ts-runidle-configured-exponential-bank-7
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 3) (a (ts-engine-lut-bank 6 4)) (b (ts-engine-lut-high-word 7))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 6) (ts-engine-lut-high-word 7))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-5
 (unsigned-byte-p 11 (svex-eval (ts-engine-lut-high-word 5) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-5 ts-runidle-configured-exponential-payload-from-bank-6
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 7) (a (ts-engine-lut-bank 5 4)) (b (ts-engine-lut-high-word 6))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 5))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-4
 (unsigned-byte-p 15 (svex-eval (ts-engine-lut-high-word 4) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-4 ts-runidle-configured-exponential-payload-from-bank-5
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 11) (a (ts-engine-lut-bank 4 4)) (b (ts-engine-lut-high-word 5))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 4))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-3
 (unsigned-byte-p 19 (svex-eval (ts-engine-lut-high-word 3) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-3 ts-runidle-configured-exponential-payload-from-bank-4
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 15) (a (ts-engine-lut-bank 3 4)) (b (ts-engine-lut-high-word 4))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 3))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-2
 (unsigned-byte-p 23 (svex-eval (ts-engine-lut-high-word 2) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-2 ts-runidle-configured-exponential-payload-from-bank-3
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 19) (a (ts-engine-lut-bank 2 4)) (b (ts-engine-lut-high-word 3))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 2))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-1
 (unsigned-byte-p 27 (svex-eval (ts-engine-lut-high-word 1) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-1 ts-runidle-configured-exponential-payload-from-bank-2
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 23) (a (ts-engine-lut-bank 1 4)) (b (ts-engine-lut-high-word 2))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 1))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-configured-exponential-payload-from-bank-0
 (unsigned-byte-p 31 (svex-eval (ts-engine-lut-high-word 0) (ts-qn-env p (ts-machine-cold powerup))))
 :hints (("Goal" :use (ts-runidle-configured-exponential-bank-0 ts-runidle-configured-exponential-payload-from-bank-1
    (:instance ts-runidle-joining-sized-registers-types-the-packed-word
      (width 4) (high-width 27) (a (ts-engine-lut-bank 0 4)) (b (ts-engine-lut-high-word 1))
      (env (ts-qn-env p (ts-machine-cold powerup)))))
  :expand ((ts-engine-lut-high-word 0))
  :in-theory (union-theories '(natp (:e zp) (:e <) (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(defun ts-runidle-lut-word-types-p (env)
 (and (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" nil) env))
      (unsigned-byte-p 31 (svex-eval (ts-engine-lut-high-word 0) env))))
(defun ts-runidle-defined-idle-cursor-p (env)
 (and (equal (svex-eval (ts-launch-observe :busy) env) 0)
      (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env))
      (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
      (unsigned-byte-p 1 (svex-eval (ts-control-cancel-form) env))))

(local (defthmd ts-runidle-cancel-types-satisfy-the-hardware-guards
 (implies (and (equal (svex-eval (ts-control-cancel-form) env) 1)
               (ts-runidle-lut-word-types-p env))
   (and (equal (svex-eval (ts-runidle-cancel) env) 1)
        (equal (svex-eval (ts-runidle-lut-type-guard) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-lut-word-types-p ts-runidle-cancel ts-runidle-lut-type-guard
    ts-product-clock-defined-size-makes-the-test-true ts-kpage-known-equality ts-kpage-eval-bitand
    m5d-vg-all endp car-cons cdr-cons ts-row-eval-of-integer (:e 4vec-bitand) (:e natp)
    (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-idle-types-satisfy-the-hardware-guard
 (implies (and (ts-runidle-defined-idle-cursor-p env) (ts-dual-lut-idle env))
   (equal (svex-eval (ts-runidle-cursor-checked-lookup-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-defined-idle-cursor-p ts-dual-lut-idle
    ts-runidle-cursor-checked-lookup-guard ts-product-clock-defined-size-makes-the-test-true
    ts-kpage-known-equality ts-kpage-eval-bitand m5d-vg-all endp car-cons cdr-cons ts-row-eval-of-integer
    (:e 4vec-bitand) (:e natp) (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-a-passive-or-cancelled-clock-prepares-the-next-lookup-fields
 (implies (or (and (ts-dual-lut-idle env) (ts-runidle-defined-idle-cursor-p env))
              (and (ts-runidle-lut-word-types-p env) (equal (svex-eval (ts-control-cancel-form) env) 1)))
   (and (equal (svex-eval (ts-exp-field "exp_valid" t) env) 0)
        (equal (svex-eval (ts-exp-field "exp_range" t) env) 0)
        (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" t) env))
        (unsigned-byte-p 31 (svex-eval (ts-exp-next-payload 0) env))))
 :hints (("Goal" :use (
     (:instance ts-exp-num-symbolic-test-is-the-unsigned-type (w 1) (term (ts-exp-field "endpoint_select_q" t)))
     (:instance ts-exp-num-symbolic-test-is-the-unsigned-type (w 31) (term (ts-exp-next-payload 0)))
     ts-runidle-cancel-clears-exponential-valid ts-runidle-cancel-clears-exponential-range
     ts-runidle-cancel-preserves-defined-exponential-endpoint ts-runidle-cancel-preserves-defined-exponential-payload
     ts-runidle-a-typed-passive-core-keeps-exponential-valid-low ts-runidle-a-typed-passive-core-keeps-exponential-range-low
     ts-runidle-a-typed-passive-core-keeps-exponential-endpoint-defined ts-runidle-a-typed-passive-core-keeps-exponential-payload-defined
     ts-runidle-cancel-types-satisfy-the-hardware-guards ts-runidle-idle-types-satisfy-the-hardware-guard)
  :in-theory (union-theories '(ts-runidle-cursor-checked-lut ts-runidle-lut-checked ts-runidle-cancelled-lut-type
     ts-dual-lut-result ts-kpage-select-true ts-head-clock-sized ts-head-clock-eval-constant-test
     ts-row-eval-of-integer member-equal car-cons cdr-cons endp (:e endp) (:e integerp) (:e consp)
     (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-runidle-a-cancelled-or-typed-idle-clock-prepares-the-lookup-pipeline
 (let ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx)
           (or (and (ts-dual-lut-ready-p prior) (ts-runidle-defined-idle-cursor-p before))
               (and (ts-runidle-lut-word-types-p before) (equal (svex-eval (ts-control-cancel-form) before) 1))))
  (ts-dual-lut-ready-p out)))
 :hints (("Goal" :use (
    (:instance ts-runidle-a-passive-or-cancelled-clock-prepares-the-next-lookup-fields (env (ts-row-edge-env rst rx prior)))
    (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (list rst rx)))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_valid") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_range") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "endpoint_select_q") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-packed-payload (next-rst nil) (next-rx nil)))
   :in-theory (union-theories '(ts-dual-lut-ready-p ts-dual-lut-idle ts-qn-env
     bitp member-equal endp car-cons cdr-cons (:e endp) (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-runidle-reset-guard ()
 (m5d-vg-test '=== (ts-row-pre-contact-term "reset_n") 0))
(defun ts-runidle-reset-cancel-contact (actual)
 (ts-qd-selected (ts-runidle-reset-guard) (if actual (ts-control-cancel-form) 1)))
(ts-factor-compare (ts-runidle-reset-cancel-contact t) (ts-runidle-reset-cancel-contact nil)
                   ts-runidle-the-fitted-service-reset-asserts-cancel)
(local (defthmd ts-runidle-the-qualified-reset-pin-always-asserts-cancel
 (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env 0 rx prior)) 1)
 :hints (("Goal" :use ((:instance ts-runidle-the-fitted-service-reset-asserts-cancel (env (ts-row-edge-env 0 rx prior)))
        (:instance ts-rng-reset-contact-is-the-qualified-service-pin (rst 0)))
   :in-theory (union-theories '(ts-runidle-reset-cancel-contact ts-runidle-reset-guard ts-kpage-known-equality
     ts-kpage-select-true ts-row-eval-of-integer (:e bitp) (:e equal) (:e integerp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-runidle-the-cancel-clock-leaves-both-arithmetic-engines-ready
 (let ((next (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env rst rx prior)) 1))
   (and (ts-fp-safe-p next) (ts-iter-initial-engines-p pins next))))
 :hints (("Goal" :use (
     (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
        (p (car pins)) (prior (ts-row-state-after prior (list rst rx))))
     (:instance ts-div-reset-or-cancel-clears-both-divide-by-zero-flags
        (next-rst (caar pins)) (next-rx (cadar pins)))
     (:instance ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
        (root nil) (next-rst (caar pins)) (next-rx (cadar pins)))
     (:instance ts-slow-the-cancel-or-reset-signal-initializes-every-engine-control
        (root t) (next-rst (caar pins)) (next-rx (cadar pins))))
   :in-theory (union-theories '(ts-qn-env ts-iter-initial-engines-p ts-iter-engine-idle-p
      car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e booleanp) (:e unsigned-byte-p) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-runidle-the-first-configured-reset-clock-prepares-all-arithmetic-engines
 (let* ((cold (ts-machine-cold powerup)) (out (ts-row-state-after cold (list 0 rx))))
 (implies (bitp rx)
    (and (ts-fp-safe-p out) (ts-iter-initial-engines-p pins out) (ts-dual-lut-ready-p out))))
 :hints (("Goal" :use (
    (:instance ts-runidle-the-cancel-clock-leaves-both-arithmetic-engines-ready
         (rst 0) (prior (ts-machine-cold powerup)))
    (:instance ts-runidle-the-qualified-reset-pin-always-asserts-cancel (prior (ts-machine-cold powerup)))
    (:instance ts-runidle-exponential-endpoint-configures-as-a-single-bit (p (list 0 rx)))
    (:instance ts-runidle-configured-exponential-payload-from-bank-0 (p (list 0 rx)))
    (:instance ts-runidle-a-cancelled-or-typed-idle-clock-prepares-the-lookup-pipeline
         (rst 0) (prior (ts-machine-cold powerup))))
  :in-theory (union-theories '(ts-runidle-lut-word-types-p ts-qn-env car-cons cdr-cons
     (:e cons) (:e car) (:e cdr) (:e bitp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-runidle-configured-power-up-supplies-the-first-arithmetic-ready-state
 (let ((out (mv-nth 0 (ts-configured-first-rise powerup fall-first row))))
 (implies (acl2::s14-pu-row-p row)
    (and (ts-fp-safe-p out) (ts-iter-initial-engines-p pins out) (ts-dual-lut-ready-p out))))
 :hints (("Goal" :use (
      (:instance ts-runidle-the-first-configured-reset-clock-prepares-all-arithmetic-engines (rx (cadddr row)))
      (:instance acl2::s14-pu-first-service-edge-has-reset (acl2::fall-first fall-first)))
  :in-theory (union-theories '(ts-configured-first-rise ts-row-state-after acl2::s14-pu-row-p
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e mv-nth))
    (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
