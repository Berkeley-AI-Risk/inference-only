; Derive the exact addressed, four-valued key/value cache bit on both fitted attention read clocks.
(in-package "SV")
(include-book "fitted-trained-original-tape-through-first-layer-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-krd-q (v b p next) (ts-add-reg (ts-kcell-path v b p "bp_reg_sync") next))
(defun ts-krd-mux (v b p) (ts-kcell-arg 1 (ts-kcell-arg 1 (ts-krd-q v b p t))))
(defun ts-krd-enable (v b) (ts-kcell-arg 0 (ts-krd-mux v b 0)))
(defun ts-krd-address (v) (ts-kcell-arg 0 (ts-kcell-arg 1 (ts-krd-mux v 0 0))))
(defun ts-krd-next (v b p)
 (let* ((old (ts-krd-q v b p nil)) (ram (ts-kcell-ram v b p nil)) (frame (svex-call 'concat (list 16384 ram (4vec-x))))
        (read (svex-call 'partsel (list (ts-krd-address v) 1 frame))) (mux (svex-call '?* (list (ts-krd-enable v b) read old))))
   (svex-call 'concat (list 32 (svex-call 'concat (list 1 mux (svex-call 'rsh (list 1 old)))) 0))))
(defun ts-krd-checked (v b n)
 (if (zp n) t (and (hons-equal (ts-krd-q v b (1- n) t) (ts-krd-next v b (1- n))) (ts-krd-checked v b (1- n)))))
(local (assert-event (and (ts-krd-checked nil 0 16) (ts-krd-checked nil 1 16) (ts-krd-checked t 0 16) (ts-krd-checked t 1 16))))
(local (defthmd ts-krd-plane-below
 (implies (and (natp p) (natp n) (< p n) (ts-krd-checked v b n)) (equal (ts-krd-q v b p t) (ts-krd-next v b p)))
 :hints (("Goal" :induct (ts-krd-checked v b n) :in-theory (e/d (ts-krd-checked hons-equal) (ts-krd-q ts-krd-next))))))
(defthmd ts-krd-all-64-fitted-cache-read-planes-select-the-addressed-bit-or-hold
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16)) (equal (ts-krd-q v b p t) (ts-krd-next v b p)))
 :hints (("Goal" :use ((:instance ts-krd-plane-below (n 16))) :cases ((equal v t) (equal b 0))
     :in-theory (union-theories '(booleanp bitp (:e natp) (:e equal) (:e ts-krd-checked)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-krd-frame
 (implies (unsigned-byte-p 14 ra) (equal (4vec-part-select ra 1 (4vec-concat 16384 ram (4vec-x))) (4vec-part-select ra 1 ram)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
      2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
      (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (fgl::def-fgl-thm ts-krd-register-low
 (equal (4vec-part-select 0 1 (4vec-concat 32 (4vec-concat 1 bit tail) 0)) (4vec-part-select 0 1 bit))))
(local (defthmd ts-krd-low-idempotent
 (implies (unsigned-byte-p 14 offset) (equal (4vec-part-select 0 1 (4vec-part-select offset 1 word)) (4vec-part-select offset 1 word)))
 :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val unsigned-byte-p)
   (ash expt floor mod logbitp loghead logtail logapp))) (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-krd-read-select
 (equal (svex-eval (svex-call 'partsel (list ra 1 ram)) env)
      (4vec-part-select (svex-eval ra env) 1 (svex-eval ram env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply ts-row-eval-of-integer) (4vec-part-select))))))
(local (defthmd ts-krd-enabled
 (implies (bitp (svex-eval en env))
   (equal (svex-eval (svex-call '?* (list en yes no)) env) (if (equal (svex-eval en env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-?* 3vec-?* 4vec-fix)))))
(defthmd ts-krd-a-cache-read-captures-the-selected-four-valued-memory-bit
 (let ((en (svex-eval (ts-krd-enable v b) env)) (ra (svex-eval (ts-krd-address v) env)))
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16) (bitp en) (implies (equal en 1) (unsigned-byte-p 14 ra)))
  (equal (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p t) env))
     (if (equal en 1) (4vec-part-select ra 1 (svex-eval (ts-kcell-ram v b p nil) env))
       (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p nil) env))))))
 :hints (("Goal" :use (ts-krd-all-64-fitted-cache-read-planes-select-the-addressed-bit-or-hold)
   :cases ((equal (svex-eval (ts-krd-enable v b) env) 1))
   :in-theory (union-theories '(ts-krd-next ts-krd-enabled ts-krd-read-select ts-row-eval-constant-width-concat ts-row-eval-of-integer
      ts-krd-frame ts-krd-register-low ts-krd-low-idempotent svex-eval-of-quoted (:e svex-eval) (:e svex-quote->val) (:e svex-kind)
      (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-krd-pc (v) (if v 51 43))
(defun ts-krd-guard (v age)
 (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) age) (ts-head-clock-sized 3 (ts-launch-observe :layer))
    (m5d-vg-test '< (ts-launch-observe :layer) 5) (ts-head-clock-sized 3 (ts-gain-row))
    (ts-head-clock-sized 7 (ts-launch-observe :column)) (ts-head-clock-sized 3 (ts-launch-observe :inner)))))
(defun ts-krd-index-form ()
 (svex-call 'concat (list 3 (ts-launch-observe :inner)
  (svex-call 'concat (list 2 (svex-call 'rsh (list 1 (ts-gain-row)))
   (svex-call 'concat (list 7 (ts-launch-observe :column) (s14-public-limit-term 2 (ts-launch-observe :layer)))))))))
(defun ts-krd-port (v b age addr actual)
 (ts-qd-selected (ts-krd-guard v age)
  (if addr (if actual (ts-krd-address v) (ts-krd-index-form))
     (if actual (ts-krd-enable v b) (if (equal age 1) 0 (m5d-vg-test '=== (m5d-vg-test '< (ts-launch-observe :layer) 4) (if (equal b 0) 1 0)))))))
(ts-factor-compare (ts-krd-port nil 0 0 t t) (ts-krd-port nil 0 0 t nil) ts-krd-key-address)
(ts-factor-compare (ts-krd-port nil 0 0 nil t) (ts-krd-port nil 0 0 nil nil) ts-krd-key-enable-0-0)
(ts-factor-compare (ts-krd-port nil 1 0 nil t) (ts-krd-port nil 1 0 nil nil) ts-krd-key-enable-1-0)
(ts-factor-compare (ts-krd-port nil 0 1 nil t) (ts-krd-port nil 0 1 nil nil) ts-krd-key-enable-0-1)
(ts-factor-compare (ts-krd-port nil 1 1 nil t) (ts-krd-port nil 1 1 nil nil) ts-krd-key-enable-1-1)
(ts-factor-compare (ts-krd-port t 0 0 t t) (ts-krd-port t 0 0 t nil) ts-krd-value-address)
(ts-factor-compare (ts-krd-port t 0 0 nil t) (ts-krd-port t 0 0 nil nil) ts-krd-value-enable-0-0)
(ts-factor-compare (ts-krd-port t 1 0 nil t) (ts-krd-port t 1 0 nil nil) ts-krd-value-enable-1-0)
(ts-factor-compare (ts-krd-port t 0 1 nil t) (ts-krd-port t 0 1 nil nil) ts-krd-value-enable-0-1)
(ts-factor-compare (ts-krd-port t 1 1 nil t) (ts-krd-port t 1 1 nil nil) ts-krd-value-enable-1-1)

(local (defthmd ts-krd-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-krd-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-krd-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-krd-known-equality m5d-vg-all ts-krd-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))


(local (defthmd ts-krd-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-krd-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-krd-index-bounds
 (unsigned-byte-p 14 (ts-kport-index ell pos row))
 :hints (("Goal" :in-theory (enable ts-kport-index unsigned-byte-p-of-logapp unsigned-byte-p-of-loghead)))))
(defun ts-krd-clock-p (v age head col inner ell env)
 (and (booleanp v) (bitp age) (ts-factor-clock-p (ts-krd-pc v) age env)
      (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (unsigned-byte-p 3 inner)
      (equal (svex-eval (ts-launch-observe :layer) env) ell) (equal (svex-eval (ts-gain-row) env) head)
      (equal (svex-eval (ts-launch-observe :column) env) col) (equal (svex-eval (ts-launch-observe :inner) env) inner)))
(local (defthmd ts-krd-guard-on
 (implies (ts-krd-clock-p v age head col inner ell env) (equal (svex-eval (ts-krd-guard v age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-krd-clock-p ts-krd-pc ts-krd-guard ts-krd-cursor-value ts-krd-less-than
    ts-product-clock-defined-size-makes-the-test-true ts-krd-eval-bitand m5d-vg-all ts-row-eval-of-integer acl2::unsigned-byte-p-forward bitp
    endp car-cons cdr-cons (:e integerp) (:e natp) (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defun ts-krd-row (head inner) (logapp 3 inner (loghead 2 (logtail 1 head))))
(local (fgl::def-fgl-thm ts-krd-index-layout
 (equal (logapp 3 inner (logapp 2 (logtail 1 head) (logapp 7 col (loghead 2 ell)))) (ts-kport-index ell col (ts-krd-row head inner)))))
(local (defthmd ts-krd-address-value
 (implies (ts-krd-clock-p v age head col inner ell env)
    (equal (svex-eval (ts-krd-index-form) env) (ts-kport-index ell col (ts-krd-row head inner))))
 :hints (("Goal" :in-theory (union-theories '(ts-krd-clock-p ts-krd-index-form ts-krd-index-layout
    ts-product-clock-known-right-shift-is-logtail ts-rng-width-on-an-integer ts-rng-concat-on-integers
    acl2::unsigned-byte-p-forward (:t logtail) (:t loghead) (:t logapp) (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-krd-address-checks
 (implies (booleanp v) (equal (svex-eval (ts-krd-port v 0 0 t t) env) (svex-eval (ts-krd-port v 0 0 t nil) env)))
 :hints (("Goal" :use (ts-krd-key-address ts-krd-value-address) :cases (v) :in-theory (union-theories '(booleanp) (theory 'minimal-theory))))))
(local (defthmd ts-krd-enable-checks
 (implies (and (booleanp v) (bitp age) (bitp b)) (equal (svex-eval (ts-krd-port v b age nil t) env) (svex-eval (ts-krd-port v b age nil nil) env)))
 :hints (("Goal" :use (ts-krd-key-enable-0-0 ts-krd-key-enable-0-1 ts-krd-key-enable-1-0 ts-krd-key-enable-1-1 ts-krd-value-enable-0-0 ts-krd-value-enable-0-1 ts-krd-value-enable-1-0 ts-krd-value-enable-1-1)
   :cases (v (equal b 0) (equal age 0)) :in-theory (union-theories '(booleanp bitp (:e equal)) (theory 'minimal-theory))))))
(defun ts-krd-bank (ell) (if (< ell 4) 0 1))
(defthmd ts-krd-the-cache-enables-and-address-select-the-layer-referenced-position-and-head-pair
 (implies (and (ts-krd-clock-p v age head col inner ell env) (bitp b))
   (and (equal (svex-eval (ts-krd-enable v b) env) (if (and (equal age 0) (equal b (ts-krd-bank ell))) 1 0))
        (implies (equal age 0) (equal (svex-eval (ts-krd-address v) env) (ts-kport-index ell col (ts-krd-row head inner))))))
 :hints (("Goal" :use (ts-krd-enable-checks ts-krd-address-checks ts-krd-address-value ts-krd-guard-on)
    :cases ((equal age 0) (< ell 4) (equal b 0)) :in-theory (union-theories '(ts-krd-port ts-krd-clock-p ts-krd-bank ts-krd-select-true
      ts-krd-less-than ts-krd-known-equality ts-row-eval-of-integer bitp acl2::unsigned-byte-p-forward (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-krd-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-krd-names-ok (v b reg n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-kcell-path v b (1- n) reg)) (ts-krd-names-ok v b reg (1- n))))))
(local (defthmd ts-krd-name-below
 (implies (and (natp p) (natp n) (< p n) (ts-krd-names-ok v b reg n))
   (ts-head-weight-path-compatible-p (ts-kcell-path v b p reg)))
 :hints (("Goal" :induct (ts-krd-names-ok v b reg n) :in-theory (e/d (ts-krd-names-ok) (ts-kcell-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-krd-path-compatible
 (implies (and (member-equal reg '("ram_MEM" "bp_reg_sync")) (booleanp v) (bitp b) (natp p) (< p 16)) (ts-head-weight-path-compatible-p (ts-kcell-path v b p reg)))
 :hints (("Goal" :use ((:instance ts-krd-name-below (n 16))) :cases ((equal reg "ram_MEM") (equal v t) (equal b 0))
       :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) booleanp bitp (:e natp) (:e ts-krd-names-ok) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-krd-bit (v b p prior) (4vec-part-select 0 1 (svex-env-lookup (s14-public-register-key (ts-kcell-path v b p "bp_reg_sync")) prior)))
(local (defthmd ts-krd-before
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16))
  (and (equal (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p nil) (ts-qn-env pin prior))) (ts-krd-bit v b p prior))
       (equal (svex-eval (ts-kcell-ram v b p nil) (ts-qn-env pin prior)) (ts-kcell-word v b p prior))))
 :hints (("Goal" :use ((:instance ts-krd-path-compatible (reg "ram_MEM")) (:instance ts-krd-path-compatible (reg "bp_reg_sync"))
     (:instance ts-krd-old-register-lookup (p pin) (path (ts-kcell-path v b p "ram_MEM")))
     (:instance ts-krd-old-register-lookup (p pin) (path (ts-kcell-path v b p "bp_reg_sync"))))
   :in-theory (union-theories '(ts-krd-q ts-krd-bit ts-kcell-ram ts-kcell-word (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-krd-after
 (implies (ts-qn-bits-p pin)
 (equal (ts-krd-bit v b p (ts-row-state-after prior pin)) (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p t) (ts-qn-env pin prior)))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-kcell-path v b p "bp_reg_sync")) (rst (car pin)) (rx (cadr pin))))
   :in-theory (union-theories '(ts-krd-bit ts-krd-q ts-row-state-after ts-qn-bits-p ts-qn-env ts-add-reg (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-krd-one-attention-clock-loads-only-the-selected-cache-plane
 (implies (and (ts-qn-bits-p pin) (ts-krd-clock-p v age head col inner ell (ts-qn-env pin prior))
           (booleanp v) (bitp b) (natp p) (< p 16))
  (equal (ts-krd-bit v b p (ts-row-state-after prior pin))
    (if (and (equal age 0) (equal b (ts-krd-bank ell)))
     (ts-kcell-bit v b p (ts-kport-index ell col (ts-krd-row head inner)) prior) (ts-krd-bit v b p prior))))
 :hints (("Goal" :use ((:instance ts-krd-the-cache-enables-and-address-select-the-layer-referenced-position-and-head-pair (env (ts-qn-env pin prior)))
    (:instance ts-krd-a-cache-read-captures-the-selected-four-valued-memory-bit (env (ts-qn-env pin prior)))
    (:instance ts-krd-index-bounds (pos col) (row (ts-krd-row head inner))))
   :cases ((and (equal age 0) (equal b (ts-krd-bank ell))))
   :in-theory (union-theories '(ts-krd-before ts-krd-after ts-kcell-bit bitp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-krd-the-two-read-clocks-deliver-the-original-cache-bit-at-arithmetic-issue
 (implies (and (ts-qn-bits-p read) (ts-qn-bits-p hold) (booleanp v) (natp p) (< p 16)
       (ts-krd-clock-p v 0 head col inner ell (ts-qn-env read prior))
       (ts-krd-clock-p v 1 head col inner ell (ts-factor-rising-env read hold prior)))
  (equal (ts-krd-bit v (ts-krd-bank ell) p (ts-row-state-after (ts-row-state-after prior read) hold))
     (ts-kcell-bit v (ts-krd-bank ell) p (ts-kport-index ell col (ts-krd-row head inner)) prior)))
 :hints (("Goal" :use ((:instance ts-krd-one-attention-clock-loads-only-the-selected-cache-plane (age 0) (pin read) (b (ts-krd-bank ell)))
   (:instance ts-krd-one-attention-clock-loads-only-the-selected-cache-plane (prior (ts-row-state-after prior read)) (age 1) (pin hold) (b (ts-krd-bank ell))))
  :in-theory (union-theories '(ts-factor-rising-env ts-krd-bank bitp (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
