; Fit03 trained key/value cache bank selection, write address and data, at active legal clocks.
(in-package "SV")
(include-book "fitted-trained-key-value-cache-physical-writes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-kport-bounded-live ()
 (m5d-vg-all (list (ts-qa-live) (svex-call 'bitor (list (m5d-vg-test '=== (ts-gm-sites '(38 39)) 0) (ts-head-clock-sized 5 (ts-gain-row)))) (ts-head-clock-sized 3 (ts-launch-observe :layer))
     (m5d-vg-test '< (ts-launch-observe :layer) 5) (ts-head-clock-sized 7 (ts-launch-observe :position)))))
(defun ts-kport-site (v) (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :pc) (if v 39 38))
      (m5d-vg-test '=== (ts-launch-observe :age) 7))))
(defun ts-kport-strobe (v b)
 (m5d-vg-all (list (ts-kport-site v) (m5d-vg-test '=== (m5d-vg-test '< (ts-launch-observe :layer) 4) (if (equal b 0) 1 0)))))
(defun ts-kport-expected-address ()
 (svex-call 'concat (list 5 (ts-gain-row) (svex-call 'concat (list 7 (ts-launch-observe :position) (s14-public-limit-term 2 (ts-launch-observe :layer)))))))
(defun ts-kport-bounded-enable-term (v b actual)
 (ts-qd-selected (ts-kport-bounded-live) (if actual (ts-kcell-enable v b) (ts-kport-strobe v b))))
(defun ts-kport-bounded-address-term (v actual)
 (ts-qd-selected (m5d-vg-all (list (ts-kport-bounded-live) (ts-kport-site v) (ts-head-clock-sized 5 (ts-gain-row))))
     (if actual (ts-kcell-address v) (ts-kport-expected-address))))
(ts-factor-compare (ts-kport-bounded-enable-term nil 0 t) (ts-kport-bounded-enable-term nil 0 nil) ts-kport-key-low-enable)
(ts-factor-compare (ts-kport-bounded-enable-term nil 1 t) (ts-kport-bounded-enable-term nil 1 nil) ts-kport-key-high-enable)
(ts-factor-compare (ts-kport-bounded-enable-term t 0 t) (ts-kport-bounded-enable-term t 0 nil) ts-kport-value-low-enable)
(ts-factor-compare (ts-kport-bounded-enable-term t 1 t) (ts-kport-bounded-enable-term t 1 nil) ts-kport-value-high-enable)
(ts-factor-compare (ts-kport-bounded-address-term nil t) (ts-kport-bounded-address-term nil nil) ts-kport-key-address)
(ts-factor-compare (ts-kport-bounded-address-term t t) (ts-kport-bounded-address-term t nil) ts-kport-value-address)

(defun ts-kport-word () (ts-head-score-word-form "head_score" 40))
(defun ts-kport-data-term (v p actual)
 (ts-qd-selected (m5d-vg-all (list (ts-kport-bounded-live) (ts-kport-site v) (ts-head-clock-sized 40 (ts-kport-word))))
   (if actual (svex-call 'partsel (list 0 1 (ts-kcell-data v p))) (svex-call 'partsel (list p 1 (ts-kport-word))))))
(defmacro ts-kport-data-check (v p name)
 `(ts-factor-compare (ts-kport-data-term ,v ,p t) (ts-kport-data-term ,v ,p nil) ,name))
(ts-kport-data-check nil 0 ts-kport-key-data-0)
(ts-kport-data-check nil 1 ts-kport-key-data-1)
(ts-kport-data-check nil 2 ts-kport-key-data-2)
(ts-kport-data-check nil 3 ts-kport-key-data-3)
(ts-kport-data-check nil 4 ts-kport-key-data-4)
(ts-kport-data-check nil 5 ts-kport-key-data-5)
(ts-kport-data-check nil 6 ts-kport-key-data-6)
(ts-kport-data-check nil 7 ts-kport-key-data-7)
(ts-kport-data-check nil 8 ts-kport-key-data-8)
(ts-kport-data-check nil 9 ts-kport-key-data-9)
(ts-kport-data-check nil 10 ts-kport-key-data-10)
(ts-kport-data-check nil 11 ts-kport-key-data-11)
(ts-kport-data-check nil 12 ts-kport-key-data-12)
(ts-kport-data-check nil 13 ts-kport-key-data-13)
(ts-kport-data-check nil 14 ts-kport-key-data-14)
(ts-kport-data-check nil 15 ts-kport-key-data-15)
(ts-kport-data-check t 0 ts-kport-value-data-0)
(ts-kport-data-check t 1 ts-kport-value-data-1)
(ts-kport-data-check t 2 ts-kport-value-data-2)
(ts-kport-data-check t 3 ts-kport-value-data-3)
(ts-kport-data-check t 4 ts-kport-value-data-4)
(ts-kport-data-check t 5 ts-kport-value-data-5)
(ts-kport-data-check t 6 ts-kport-value-data-6)
(ts-kport-data-check t 7 ts-kport-value-data-7)
(ts-kport-data-check t 8 ts-kport-value-data-8)
(ts-kport-data-check t 9 ts-kport-value-data-9)
(ts-kport-data-check t 10 ts-kport-value-data-10)
(ts-kport-data-check t 11 ts-kport-value-data-11)
(ts-kport-data-check t 12 ts-kport-value-data-12)
(ts-kport-data-check t 13 ts-kport-value-data-13)
(ts-kport-data-check t 14 ts-kport-value-data-14)
(ts-kport-data-check t 15 ts-kport-value-data-15)

(defun ts-kport-address-width-term (v actual)
 (ts-qd-selected (ts-kport-bounded-live) (if actual (ts-head-clock-sized 14 (ts-kcell-address v)) -1)))
(ts-factor-compare (ts-kport-address-width-term nil t) (ts-kport-address-width-term nil nil) ts-kport-key-address-width)
(ts-factor-compare (ts-kport-address-width-term t t) (ts-kport-address-width-term t nil) ts-kport-value-address-width)

(local (defthmd ts-kport-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kport-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-kport-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-kport-known-equality ts-kport-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-kport-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kport-cursor-live (implies (ts-qa-clock-p env) (equal (svex-eval (ts-qa-live) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-qa-clock-p ts-qa-live ts-kport-known-equality ts-kport-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
   (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))

(local (defthmd ts-kport-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))

(defun ts-kport-clock-p (env)
 (let ((ell (svex-eval (ts-launch-observe :layer) env)) (pos (svex-eval (ts-launch-observe :position) env)))
  (and (ts-qa-clock-p env) (unsigned-byte-p 5 (svex-eval (ts-gain-row) env)) (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos))))
(local (defthmd ts-kport-live-on
 (implies (ts-kport-clock-p env) (equal (svex-eval (ts-kport-bounded-live) env) 1))
 :hints (("Goal" :cases ((member-equal (svex-eval (ts-launch-observe :pc) env) '(38 39)))
    :in-theory (union-theories '(ts-kport-clock-p ts-kport-bounded-live ts-kport-cursor-live ts-kport-known-equality ts-kport-eval-bitor
       ts-kport-sites-equality ts-kport-eval-bitand ts-kport-less-than ts-product-clock-defined-size-makes-the-test-true m5d-vg-all
       ts-row-eval-of-integer acl2::unsigned-byte-p-forward endp car-cons cdr-cons (:e integer-listp) (:e integerp) (:e natp) (:e 4vec-bitand)
       (:e 4vec-bitor) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-kport-retire-p (v env)
 (and (equal (svex-eval (ts-launch-observe :pc) env) (if v 39 38)) (equal (svex-eval (ts-launch-observe :age) env) 7)))
(defun ts-kport-write-p (v b env)
 (and (ts-kport-retire-p v env) (equal b (if (< (svex-eval (ts-launch-observe :layer) env) 4) 0 1))))
(local (defthmd ts-kport-site-on
 (equal (svex-eval (ts-kport-site v) env) (if (ts-kport-retire-p v env) 1 0))
 :hints (("Goal" :in-theory (union-theories '(ts-kport-site ts-kport-retire-p ts-kport-known-equality m5d-vg-all ts-kport-eval-bitand
        ts-row-eval-of-integer endp cdr-cons car-cons (:e integerp) (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kport-strobe-value
 (implies (and (ts-kport-clock-p env) (bitp b)) (equal (svex-eval (ts-kport-strobe v b) env) (if (ts-kport-write-p v b env) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(ts-kport-clock-p ts-kport-write-p ts-kport-strobe ts-kport-site-on ts-kport-known-equality ts-kport-less-than
       bitp ts-row-eval-of-integer acl2::unsigned-byte-p-forward m5d-vg-all ts-kport-eval-bitand endp cdr-cons car-cons
       (:e integerp) (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-kport-index (ell pos row) (logapp 5 row (logapp 7 pos (loghead 2 ell))))
(local (defthmd ts-kport-index-bounds
 (unsigned-byte-p 14 (ts-kport-index ell pos row))
 :hints (("Goal" :in-theory (enable ts-kport-index unsigned-byte-p-of-logapp unsigned-byte-p-of-loghead)))))
(local (defthmd ts-kport-address-value
 (implies (ts-kport-clock-p env)
  (equal (svex-eval (ts-kport-expected-address) env)
    (ts-kport-index (svex-eval (ts-launch-observe :layer) env) (svex-eval (ts-launch-observe :position) env) (svex-eval (ts-gain-row) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-kport-clock-p ts-kport-index ts-kport-expected-address ts-rng-width-on-an-integer ts-rng-concat-on-integers
       acl2::unsigned-byte-p-forward (:t logapp) (:t loghead) (:e natp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kport-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-kport-address-guard
 (implies (and (ts-kport-clock-p env) (ts-kport-retire-p v env))
   (equal (svex-eval (m5d-vg-all (list (ts-kport-bounded-live) (ts-kport-site v) (ts-head-clock-sized 5 (ts-gain-row)))) env) 1))
 :hints (("Goal" :use (ts-kport-live-on ts-kport-site-on)
   :in-theory (union-theories '(ts-kport-clock-p ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-kport-eval-bitand ts-row-eval-of-integer
       endp car-cons cdr-cons (:e 4vec-bitand) (:e natp) (:e integerp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kport-data-guard
 (implies (and (ts-kport-clock-p env) (ts-kport-retire-p v env) (unsigned-byte-p 40 (svex-eval (ts-kport-word) env)))
   (equal (svex-eval (m5d-vg-all (list (ts-kport-bounded-live) (ts-kport-site v) (ts-head-clock-sized 40 (ts-kport-word)))) env) 1))
 :hints (("Goal" :use (ts-kport-live-on ts-kport-site-on)
   :in-theory (union-theories '(ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-kport-eval-bitand ts-row-eval-of-integer
       endp car-cons cdr-cons (:e 4vec-bitand) (:e natp) (:e integerp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kport-all-enables
 (implies (and (booleanp v) (bitp b)) (equal (svex-eval (ts-kport-bounded-enable-term v b t) env) (svex-eval (ts-kport-bounded-enable-term v b nil) env)))
 :hints (("Goal" :use (ts-kport-key-low-enable ts-kport-key-high-enable ts-kport-value-low-enable ts-kport-value-high-enable)
   :cases (v (equal b 0)) :in-theory (union-theories '(booleanp bitp (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kport-both-addresses
 (implies (booleanp v) (equal (svex-eval (ts-kport-bounded-address-term v t) env) (svex-eval (ts-kport-bounded-address-term v nil) env)))
 :hints (("Goal" :use (ts-kport-key-address ts-kport-value-address) :cases (v) :in-theory (union-theories '(booleanp) (theory 'minimal-theory))))))
(defthmd ts-kport-the-physical-cache-enables-and-write-address-select-the-retiring-bank-layer-position-and-row
 (let ((ell (svex-eval (ts-launch-observe :layer) env)) (pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (ts-kport-clock-p env) (booleanp v) (bitp b))
  (and (equal (svex-eval (ts-kcell-enable v b) env) (if (ts-kport-write-p v b env) 1 0))
       (implies (ts-kport-retire-p v env) (equal (svex-eval (ts-kcell-address v) env) (ts-kport-index ell pos row))))))
 :hints (("Goal" :use (ts-kport-all-enables ts-kport-both-addresses ts-kport-address-guard ts-kport-live-on ts-kport-strobe-value ts-kport-address-value)
    :in-theory (union-theories '(ts-kport-bounded-enable-term ts-kport-bounded-address-term ts-kport-select-true) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kport-fourteen-bit-test
 (implies (4vec-p val) (iff (equal (4vec-bitand (4vec-bitnot (4vec-< val 0)) (4vec-< val 16384)) -1) (unsigned-byte-p 14 val)))
 :hints (("Goal" :cases ((integerp val)) :in-theory (enable 4vec-< 4vec-p 4vec->upper 4vec->lower 2vec->val 2vec-p bool->vec
       4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand unsigned-byte-p integer-range-p) :do-not-induct t))))
(local (defthmd ts-kport-fourteen-bit-unsigned-check
 (iff (equal (svex-eval (s14-public-unsigned-check 14 term) env) -1) (unsigned-byte-p 14 (svex-eval term env)))
 :hints (("Goal" :use ((:instance ts-kport-fourteen-bit-test (val (svex-eval term env))))
    :in-theory (e/d (s14-public-unsigned-check svex-eval svexlist-eval svex-apply) (4vec-< 4vec-bitand 4vec-bitnot)) :do-not-induct t))))
(local (defthmd ts-kport-address-typed-test
 (implies (equal (svex-eval (ts-head-clock-sized 14 term) env) -1) (unsigned-byte-p 14 (svex-eval term env)))
 :hints (("Goal" :use (ts-kport-fourteen-bit-unsigned-check)
    :in-theory (e/d (ts-head-clock-sized svex-eval svexlist-eval svex-apply 4vec-=== bool->vec) (s14-public-unsigned-check unsigned-byte-p)) :do-not-induct t))))
(local (defthmd ts-kport-always-typed-address
 (implies (and (booleanp v) (ts-kport-clock-p env)) (unsigned-byte-p 14 (svex-eval (ts-kcell-address v) env)))
 :hints (("Goal" :cases (v) :use (ts-kport-key-address-width ts-kport-value-address-width ts-kport-live-on
      (:instance ts-kport-address-typed-test (term (ts-kcell-address v))))
    :in-theory (union-theories '(booleanp ts-kport-address-width-term ts-kport-select-true ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kport-lane-domain
 (implies (and (natp p) (< p 16)) (member-equal p '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)))
 :hints (("Goal" :in-theory (enable natp member-equal)))))
(local (defthmd ts-kport-all-data
 (implies (and (booleanp v) (natp p) (< p 16)) (equal (svex-eval (ts-kport-data-term v p t) env) (svex-eval (ts-kport-data-term v p nil) env)))
 :hints (("Goal" :use (ts-kport-lane-domain) :cases (v)
    :in-theory (union-theories '(booleanp member-equal car-cons cdr-cons ts-kport-key-data-0 ts-kport-key-data-1 ts-kport-key-data-2 ts-kport-key-data-3 ts-kport-key-data-4 ts-kport-key-data-5 ts-kport-key-data-6 ts-kport-key-data-7 ts-kport-key-data-8 ts-kport-key-data-9 ts-kport-key-data-10 ts-kport-key-data-11 ts-kport-key-data-12 ts-kport-key-data-13 ts-kport-key-data-14 ts-kport-key-data-15 ts-kport-value-data-0 ts-kport-value-data-1 ts-kport-value-data-2 ts-kport-value-data-3 ts-kport-value-data-4 ts-kport-value-data-5 ts-kport-value-data-6 ts-kport-value-data-7 ts-kport-value-data-8 ts-kport-value-data-9 ts-kport-value-data-10 ts-kport-value-data-11 ts-kport-value-data-12 ts-kport-value-data-13 ts-kport-value-data-14 ts-kport-value-data-15
       (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kport-eval-slice
 (implies (natp p) (equal (svex-eval (svex-call 'partsel (list p 1 word)) env) (4vec-part-select p 1 (svex-eval word env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply ts-row-eval-of-integer natp) (4vec-part-select))))))
(defthmd ts-kport-the-key-and-value-copy-ports-take-the-low-16-physical-result-bits
 (implies (and (ts-kport-clock-p env) (ts-kport-retire-p v env) (unsigned-byte-p 40 (svex-eval (ts-kport-word) env))
               (booleanp v) (natp p) (< p 16))
    (equal (4vec-part-select 0 1 (svex-eval (ts-kcell-data v p) env)) (4vec-part-select p 1 (svex-eval (ts-kport-word) env))))
 :hints (("Goal" :use (ts-kport-data-guard ts-kport-all-data)
    :in-theory (union-theories '(ts-kport-data-term ts-kport-select-true ts-kport-eval-slice (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-kport-a-fitted-clock-writes-only-the-scheduled-cache-bit
 (let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-kport-word) env))
        (index (ts-kport-index (svex-eval (ts-launch-observe :layer) env)
                (svex-eval (ts-launch-observe :position) env) (svex-eval (ts-gain-row) env)))
        (written (ts-kport-write-p v b env)))
  (implies (and (ts-qn-bits-p pin) (ts-kport-clock-p env) (booleanp v) (bitp b)
                (natp p) (< p 16) (unsigned-byte-p 14 probe)
                (implies written (unsigned-byte-p 40 word)))
   (equal (ts-kcell-bit v b p probe (ts-row-state-after prior pin))
          (if (and written (equal probe index)) (4vec-part-select p 1 word)
            (ts-kcell-bit v b p probe prior)))))
 :hints (("Goal" :use ((:instance ts-kport-always-typed-address (env (ts-qn-env pin prior)))
    (:instance ts-kport-the-physical-cache-enables-and-write-address-select-the-retiring-bank-layer-position-and-row (env (ts-qn-env pin prior)))
    (:instance ts-kport-the-key-and-value-copy-ports-take-the-low-16-physical-result-bits (env (ts-qn-env pin prior)))
    ts-kcell-one-fitted-clock-only-overwrites-the-addressed-bit-in-an-enabled-cache-plane)
   :cases ((ts-kport-write-p v b (ts-qn-env pin prior)))
   :in-theory (union-theories '(ts-kport-write-p bitp (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
