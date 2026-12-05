; Follow all general multiply sites through the multiplier pair and check the six RMS input paths.
(in-package "SV")
(include-book "fitted-root-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (memoize 'ts-factor-cut-products :condition '(consp tree)))

; These are the general signed-multiplier instruction sites in the fixed program.
(defconst *ts-gm-program-counters* '(3 4 6 7 22 23 24 25 30 31 32 33 43 44 51 60 61 63 64 78 79 81 91 92 94 95))
(defun ts-gm-sites (pcs)
 (if (endp pcs) 0 (svex-call 'bitor (list (m5d-vg-test '=== (ts-launch-observe :pc) (car pcs)) (ts-gm-sites (cdr pcs))))))
(defun ts-gm-clock (pcs age)
 (m5d-vg-all (list (ts-gm-sites pcs) (m5d-vg-test '=== (ts-launch-observe :age) age)
   (m5d-vg-test '=== (ts-launch-observe :busy) 1) (m5d-vg-test '=== (ts-launch-observe :fault) 0)
   (m5d-vg-test '=== (ts-control-cancel-form) 0))))
(defun ts-gm-parts-guard (cut)
 (let ((lo (if cut (s14-public-limit-term 63 (ts-factor-macro-var nil)) (ts-factor-part nil)))
       (hi (if cut (s14-public-limit-term 63 (ts-factor-macro-var t)) (ts-factor-part t))))
  (m5d-vg-all (list (ts-gm-clock *ts-gm-program-counters* 3) (ts-product-clock-guard-defined '(63 63) (list lo hi))))))
(defun ts-gm-fabric (actual)
 (let ((lo (s14-public-limit-term 63 (ts-factor-macro-var nil))) (hi (s14-public-limit-term 63 (ts-factor-macro-var t))))
   (ts-qd-selected (ts-gm-parts-guard t)
    (if actual (ts-factor-raw-product nil)
      (s14-public-limit-term 64 (svex-call '+ (list (svex-call 'signx (list 63 lo)) (svex-call 'concat (list 26 0 hi)))))))))
(ts-factor-compare (ts-gm-fabric t) (ts-gm-fabric nil) ts-gm-all-general-multiplications-use-both-physical-partial-products)
(defthmd ts-gm-all-general-multiplies-route-the-signed-limbs-to-the-product-register
 (implies (equal (svex-eval (ts-gm-parts-guard nil) env) 1)
   (equal (svex-eval (ts-norm-a "product" t) env) (svex-eval (ts-factor-combined-product) env)))
 :hints (("Goal" :use ((:instance ts-gm-all-general-multiplications-use-both-physical-partial-products
          (env (append (svex-alist-eval (ts-factor-links) env) env)))
    (:instance svex-eval-of-svex-compose (x (ts-gm-fabric t)) (a (ts-factor-links)))
    (:instance svex-eval-of-svex-compose (x (ts-gm-fabric nil)) (a (ts-factor-links)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-parts-guard nil)) (rhs (ts-norm-a "product" t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-parts-guard nil)) (rhs (ts-factor-combined-product))))
   :in-theory (union-theories '((:e ts-gm-fabric) (:e ts-factor-links) (:e svex-compose) (:e ts-gm-parts-guard)
                (:e ts-factor-combined-product) (:e ts-norm-a) (:e svex-call) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-gm-physical-limb-size
 (implies (and (booleanp high) (integerp (svex-eval (ts-factor-dsp high t nil) env))
                  (integerp (svex-eval (ts-factor-dsp high nil nil) env)))
   (unsigned-byte-p 63 (svex-eval (ts-factor-part high) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-each-physical-dsp-produces-the-signed-product bitops::unsigned-byte-p-of-loghead
    (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-gm-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-gm-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-gm-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-gm-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-gm-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-gm-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))

(local (defthmd ts-gm-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-gm-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-gm-known-equality ts-gm-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(defthmd ts-gm-a-reached-general-instruction-enables-its-clock
 (implies (and (integer-listp pcs) (member-equal pc pcs) (natp age) (ts-factor-clock-p pc age env))
   (equal (svex-eval (ts-gm-clock pcs age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-gm-clock ts-gm-sites-equality ts-factor-clock-p ts-gm-known-equality
   m5d-vg-all ts-gm-eval-bitand ts-row-eval-of-integer natp endp car-cons cdr-cons
   (:e 4vec-bitand) (:e integerp) (:e equal) (:e consp) (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-gm-captured-pair-qualifies
 (implies (and (member-equal pc *ts-gm-program-counters*) (ts-factor-clock-p pc 3 env) (ts-factor-latched-p x y env))
    (equal (svex-eval (ts-gm-parts-guard nil) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-physical-limb-size (high t)) (:instance ts-gm-physical-limb-size (high nil))
     (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs *ts-gm-program-counters*) (age 3)))
  :in-theory (union-theories '(ts-gm-parts-guard ts-factor-latched-p ts-product-clock-defined-operands-make-the-guard-true
    ts-product-clock-defined-operands-p m5d-vg-all ts-gm-eval-bitand ts-row-eval-of-integer (:t loghead) (:e booleanp)
    (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp)
    (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-gm-all-twenty-six-instructions-write-the-exact-signed-product
 (implies (and (member-equal pc *ts-gm-program-counters*) (ts-factor-clock-p pc 3 env)
               (integerp x) (integerp y) (ts-factor-latched-p x y env))
    (equal (svex-eval (ts-norm-a "product" t) env) (loghead 64 (* (logext 47 x) (logext 33 y)))))
 :hints (("Goal" :use (ts-gm-captured-pair-qualifies
    ts-gm-all-general-multiplies-route-the-signed-limbs-to-the-product-register
    ts-factor-the-fitted-paired-multipliers-reassemble-the-exact-signed-product)
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

; Check input fetch, both DSP inputs, the accumulator, the split MAC and the scalar write.
(defun ts-rms-sites (scale) (if scale '(4 61 92) '(3 60 91)))
(defun ts-rms-ss (latched next) (ts-launch-word 48 (if latched '("core" . "ss_operand") '("core" . "ss_q")) next))
(defun ts-rms-factor (scale a)
 (if scale (if a (ts-rms-ss t nil) 256) (svex-call 'signx (list 16 (ts-factor-x)))))
(defun ts-rms-factor-bits (scale high a)
 (let ((v (ts-rms-factor scale a)))
  (cond ((not a) (s14-public-limit-term 36 v))
        (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 v))))))
        (t (s14-public-limit-term 26 v)))))
(defun ts-rms-age (kind)
 (case kind (:fetch 0) (:hold-input 1) ((:args :acc) 2) (:hold-acc 3) (:add 4) (:hold-five 5) (:hold-six 6) (otherwise 7)))
(defun ts-rms-enable (scale kind)
 (m5d-vg-all (list (ts-gm-clock (ts-rms-sites scale) (ts-rms-age kind))
   (case kind (:fetch (ts-head-clock-sized 48 (ts-rms-ss nil nil)))
     (:hold-input (ts-head-clock-sized 48 (ts-rms-ss t nil)))
     (:args (if scale (ts-head-clock-sized 48 (ts-rms-ss t nil)) (ts-head-clock-sized 16 (ts-factor-x))))
     (:acc (if scale 1 (ts-head-clock-sized 48 (ts-rms-ss t nil))))
     (:hold-acc (ts-head-clock-sized 64 (ts-norm-a "accumulator" nil)))
     (:add (ts-product-clock-guard-defined '(64 64) (list (ts-norm-a "product" nil) (ts-norm-a "accumulator" nil))))
     (otherwise (ts-head-clock-sized 64 (ts-mp-mac nil)))))))
(defun ts-rms-side (scale kind high a actual)
 (case kind (:fetch (if actual (ts-rms-ss t t) (ts-rms-ss nil nil)))
    (:hold-input (ts-rms-ss t actual))
    (:args (if actual (ts-factor-dsp high a t) (ts-rms-factor-bits scale high a)))
    (:acc (if actual (ts-norm-a "accumulator" t) (if scale 10737 (s14-public-limit-term 64 (svex-call 'signx (list 48 (ts-rms-ss t nil)))))))
    (:hold-acc (ts-norm-a "accumulator" actual))
    (:add (if actual (ts-mp-mac t) (s14-public-limit-term 64 (svex-call '+ (list (ts-norm-a "accumulator" nil) (ts-norm-a "product" nil))))))
    ((:hold-five :hold-six) (ts-mp-mac actual))
    (otherwise (if actual (if scale (ts-mp-den t t) (ts-rms-ss nil t)) (s14-public-limit-term 48 (ts-mp-mac nil))))))
(defun ts-rms-term (scale kind high a actual)
 (ts-qd-selected (ts-rms-enable scale kind) (ts-rms-side scale kind high a actual)))

(ts-factor-compare (ts-rms-term t :fetch nil nil t) (ts-rms-term t :fetch nil nil nil) ts-rms-scale-fetch)
(ts-factor-compare (ts-rms-term t :hold-input nil nil t) (ts-rms-term t :hold-input nil nil nil) ts-rms-scale-hold-input)
(ts-factor-compare (ts-rms-term t :args nil nil t) (ts-rms-term t :args nil nil nil) ts-rms-scale-args-lo-b)
(ts-factor-compare (ts-rms-term t :args nil t t) (ts-rms-term t :args nil t nil) ts-rms-scale-args-lo-a)
(ts-factor-compare (ts-rms-term t :args t nil t) (ts-rms-term t :args t nil nil) ts-rms-scale-args-hi-b)
(ts-factor-compare (ts-rms-term t :args t t t) (ts-rms-term t :args t t nil) ts-rms-scale-args-hi-a)
(ts-factor-compare (ts-rms-term t :acc nil nil t) (ts-rms-term t :acc nil nil nil) ts-rms-scale-acc)
(ts-factor-compare (ts-rms-term t :hold-acc nil nil t) (ts-rms-term t :hold-acc nil nil nil) ts-rms-scale-hold-acc)
(ts-factor-compare (ts-rms-term t :add nil nil t) (ts-rms-term t :add nil nil nil) ts-rms-scale-add)
(ts-factor-compare (ts-rms-term t :hold-five nil nil t) (ts-rms-term t :hold-five nil nil nil) ts-rms-scale-hold-five)
(ts-factor-compare (ts-rms-term t :hold-six nil nil t) (ts-rms-term t :hold-six nil nil nil) ts-rms-scale-hold-six)
(ts-factor-compare (ts-rms-term t :store nil nil t) (ts-rms-term t :store nil nil nil) ts-rms-scale-store)
(ts-factor-compare (ts-rms-term nil :fetch nil nil t) (ts-rms-term nil :fetch nil nil nil) ts-rms-squares-fetch)
(ts-factor-compare (ts-rms-term nil :hold-input nil nil t) (ts-rms-term nil :hold-input nil nil nil) ts-rms-squares-hold-input)
(ts-factor-compare (ts-rms-term nil :args nil nil t) (ts-rms-term nil :args nil nil nil) ts-rms-squares-args-lo-b)
(ts-factor-compare (ts-rms-term nil :args nil t t) (ts-rms-term nil :args nil t nil) ts-rms-squares-args-lo-a)
(ts-factor-compare (ts-rms-term nil :args t nil t) (ts-rms-term nil :args t nil nil) ts-rms-squares-args-hi-b)
(ts-factor-compare (ts-rms-term nil :args t t t) (ts-rms-term nil :args t t nil) ts-rms-squares-args-hi-a)
(ts-factor-compare (ts-rms-term nil :acc nil nil t) (ts-rms-term nil :acc nil nil nil) ts-rms-squares-acc)
(ts-factor-compare (ts-rms-term nil :hold-acc nil nil t) (ts-rms-term nil :hold-acc nil nil nil) ts-rms-squares-hold-acc)
(ts-factor-compare (ts-rms-term nil :add nil nil t) (ts-rms-term nil :add nil nil nil) ts-rms-squares-add)
(ts-factor-compare (ts-rms-term nil :hold-five nil nil t) (ts-rms-term nil :hold-five nil nil nil) ts-rms-squares-hold-five)
(ts-factor-compare (ts-rms-term nil :hold-six nil nil t) (ts-rms-term nil :hold-six nil nil nil) ts-rms-squares-hold-six)
(ts-factor-compare (ts-rms-term nil :store nil nil t) (ts-rms-term nil :store nil nil nil) ts-rms-squares-store)

(defmacro ts-rms-release-contact (scale kind high a checked name)
 `(defthmd ,name
    (implies (equal (svex-eval (ts-rms-enable ,scale ,kind) env) 1)
      (equal (svex-eval (ts-rms-side ,scale ,kind ,high ,a t) env)
             (svex-eval (ts-rms-side ,scale ,kind ,high ,a nil) env)))
    :hints (("Goal" :use (,checked
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rms-enable ,scale ,kind))
              (rhs (ts-rms-side ,scale ,kind ,high ,a t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rms-enable ,scale ,kind))
              (rhs (ts-rms-side ,scale ,kind ,high ,a nil))))
     :in-theory (union-theories '(ts-rms-term ts-qd-selected) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(ts-rms-release-contact t :fetch nil nil ts-rms-scale-fetch ts-rms-scale-fetch-released)
(ts-rms-release-contact t :hold-input nil nil ts-rms-scale-hold-input ts-rms-scale-hold-input-released)
(ts-rms-release-contact t :args nil nil ts-rms-scale-args-lo-b ts-rms-scale-args-lo-b-released)
(ts-rms-release-contact t :args nil t ts-rms-scale-args-lo-a ts-rms-scale-args-lo-a-released)
(ts-rms-release-contact t :args t nil ts-rms-scale-args-hi-b ts-rms-scale-args-hi-b-released)
(ts-rms-release-contact t :args t t ts-rms-scale-args-hi-a ts-rms-scale-args-hi-a-released)
(ts-rms-release-contact t :acc nil nil ts-rms-scale-acc ts-rms-scale-acc-released)
(ts-rms-release-contact t :hold-acc nil nil ts-rms-scale-hold-acc ts-rms-scale-hold-acc-released)
(ts-rms-release-contact t :add nil nil ts-rms-scale-add ts-rms-scale-add-released)
(ts-rms-release-contact t :hold-five nil nil ts-rms-scale-hold-five ts-rms-scale-hold-five-released)
(ts-rms-release-contact t :hold-six nil nil ts-rms-scale-hold-six ts-rms-scale-hold-six-released)
(ts-rms-release-contact t :store nil nil ts-rms-scale-store ts-rms-scale-store-released)
(ts-rms-release-contact nil :fetch nil nil ts-rms-squares-fetch ts-rms-squares-fetch-released)
(ts-rms-release-contact nil :hold-input nil nil ts-rms-squares-hold-input ts-rms-squares-hold-input-released)
(ts-rms-release-contact nil :args nil nil ts-rms-squares-args-lo-b ts-rms-squares-args-lo-b-released)
(ts-rms-release-contact nil :args nil t ts-rms-squares-args-lo-a ts-rms-squares-args-lo-a-released)
(ts-rms-release-contact nil :args t nil ts-rms-squares-args-hi-b ts-rms-squares-args-hi-b-released)
(ts-rms-release-contact nil :args t t ts-rms-squares-args-hi-a ts-rms-squares-args-hi-a-released)
(ts-rms-release-contact nil :acc nil nil ts-rms-squares-acc ts-rms-squares-acc-released)
(ts-rms-release-contact nil :hold-acc nil nil ts-rms-squares-hold-acc ts-rms-squares-hold-acc-released)
(ts-rms-release-contact nil :add nil nil ts-rms-squares-add ts-rms-squares-add-released)
(ts-rms-release-contact nil :hold-five nil nil ts-rms-squares-hold-five ts-rms-squares-hold-five-released)
(ts-rms-release-contact nil :hold-six nil nil ts-rms-squares-hold-six ts-rms-squares-hold-six-released)
(ts-rms-release-contact nil :store nil nil ts-rms-squares-store ts-rms-squares-store-released)

; Interpret the four physical input registers on the following clock.
(defmacro ts-rms-captured-input (scale name checks)
 `(local (defthmd ,name
    (implies (and (booleanp high) (booleanp a) (equal (svex-eval (ts-rms-enable ,scale :args) env) 1))
       (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-rms-factor-bits ,scale high a) env)))
    :hints (("Goal" :cases ((equal high t) (equal a t)) :use ,checks
      :in-theory (union-theories '(ts-rms-side booleanp (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-rms-captured-input t ts-rms-captured-scale (ts-rms-scale-args-lo-b-released ts-rms-scale-args-lo-a-released ts-rms-scale-args-hi-b-released ts-rms-scale-args-hi-a-released))
(ts-rms-captured-input nil ts-rms-captured-squares (ts-rms-squares-args-lo-b-released ts-rms-squares-args-lo-a-released ts-rms-squares-args-hi-b-released ts-rms-squares-args-hi-a-released))
(local (defthmd ts-rms-a-captured-input
 (implies (and (booleanp high) (booleanp a) (booleanp scale) (equal (svex-eval (ts-rms-enable scale :args) env) 1))
       (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-rms-factor-bits scale high a) env)))
 :hints (("Goal" :cases ((equal scale t)) :in-theory (union-theories '(ts-rms-captured-squares ts-rms-captured-scale booleanp) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rms-issuing-the-two-operands-fills-both-fitted-multipliers
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-rms-factor scale t) env)) (y (svex-eval (ts-rms-factor scale nil) env)))
 (implies (and (booleanp scale) (ts-qn-bits-p p) (equal (svex-eval (ts-rms-enable scale :args) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next)))
 :hints (("Goal" :use ((:instance ts-gm-sliced-high-keeps-its-sign (x (svex-eval (ts-rms-factor scale t) (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock
         ts-rms-a-captured-input ts-rms-factor-bits ts-gm-numeric-limit ts-gm-numeric-sign ts-gm-eval-slice
         acl2::logext-identity signed-byte-p integer-range-p (:t loghead) (:t logext) (:e booleanp) (:e posp) (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-rms-x (scale env)
 (if scale (svex-eval (ts-rms-ss t nil) env) (logext 16 (svex-eval (ts-factor-x) env))))
(defun ts-rms-y (scale env) (if scale 256 (logext 16 (svex-eval (ts-factor-x) env))))
(defun ts-rms-input-p (scale env)
 (if scale (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)) (unsigned-byte-p 16 (svex-eval (ts-factor-x) env))))
(local (fgl::def-fgl-thm ts-rms-activation-fits-signed-multiplier
 (and (signed-byte-p 33 (logext 16 x)) (equal (logext 33 (logext 16 x)) (logext 16 x))
      (equal (logext 47 (logext 16 x)) (logext 16 x))) :rule-classes nil))
(local (defthmd ts-rms-defined-inputs-are-numeric
 (implies (ts-rms-input-p scale env)
   (and (equal (svex-eval (ts-rms-factor scale t) env) (ts-rms-x scale env))
        (equal (svex-eval (ts-rms-factor scale nil) env) (ts-rms-y scale env))
        (integerp (ts-rms-x scale env)) (integerp (ts-rms-y scale env)) (signed-byte-p 33 (ts-rms-y scale env))))
 :hints (("Goal" :use ((:instance ts-rms-activation-fits-signed-multiplier (x (svex-eval (ts-factor-x) env))))
     :in-theory (union-theories '(ts-rms-input-p ts-rms-factor ts-rms-x ts-rms-y ts-gm-numeric-sign ts-row-eval-of-integer
       unsigned-byte-p integer-range-p (:e integerp) (:e posp) (:e signed-byte-p) (:t logext) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rms-defined-inputs-enable-issue
 (implies (and (booleanp scale) (member-equal pc (ts-rms-sites scale)) (ts-factor-clock-p pc 2 env) (ts-rms-input-p scale env))
     (equal (svex-eval (ts-rms-enable scale :args) env) 1))
 :hints (("Goal" :cases ((equal scale t)) :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rms-sites scale)) (age 2)))
    :in-theory (union-theories '(ts-rms-sites ts-rms-input-p ts-rms-enable ts-rms-age booleanp
    ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-gm-eval-bitand ts-row-eval-of-integer
    (:e member-equal) (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rms-each-site-is-a-general-multiplier
 (implies (member-equal pc (ts-rms-sites scale)) (member-equal pc *ts-gm-program-counters*))
 :hints (("Goal" :in-theory (enable ts-rms-sites member-equal)))))
(defthmd ts-rms-all-six-sites-multiply-the-physical-operands-on-consecutive-clocks
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (booleanp scale) (member-equal pc (ts-rms-sites scale)) (ts-qn-bits-p p)
               (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-rms-input-p scale env))
    (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (logext 47 (ts-rms-x scale env)) (logext 33 (ts-rms-y scale env)))))))
 :hints (("Goal" :use (ts-rms-issuing-the-two-operands-fills-both-fitted-multipliers
     (:instance ts-rms-defined-inputs-are-numeric (env (ts-qn-env p prior)))
     (:instance ts-rms-defined-inputs-enable-issue (env (ts-qn-env p prior)))
     ts-rms-each-site-is-a-general-multiplier
     (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product
         (env (ts-factor-rising-env p q prior)) (x (ts-rms-x scale (ts-qn-env p prior))) (y (ts-rms-y scale (ts-qn-env p prior)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
