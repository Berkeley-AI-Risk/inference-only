; Capture the three signed SwiGLU products from fitted RAM and scalar ports at issue, through the two DSP blocks and scalar retirement.
(in-package "SV")
(include-book "fitted-trained-exponential-retirement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-fm-multiplies* '(78 79 81))
(defun ts-fm-input (pc a)
 (case pc (78 (ts-fr-output (if a :gate :up)))
     (79 (ts-norm-a (if a "b_operand" "a_operand") nil))
     (otherwise (if a (ts-fe-operand) 256))))
(defun ts-fm-width (pc a) (if (equal pc 78) 40 (if (and (not a) (equal pc 81)) 9 64)))
(defun ts-fm-factor (pc a) (if (equal pc 78) (svex-call 'signx (list 40 (ts-fm-input pc a))) (ts-fm-input pc a)))
(defun ts-fm-bits (pc high a)
 (let ((v (ts-fm-factor pc a)))
  (cond ((not a) (s14-public-limit-term 36 (svex-call 'signx (list 33 v))))
        (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 v))))))
        (t (s14-public-limit-term 26 v)))))
(defun ts-fm-guard (pc age) (m5d-vg-all (list (ts-factor-cursor pc age)
    (case age (2 (m5d-vg-all (list (ts-head-clock-sized (ts-fm-width pc t) (ts-fm-input pc t))
             (ts-head-clock-sized (ts-fm-width pc nil) (ts-fm-input pc nil)))))
     (3 (ts-head-clock-sized 64 (ts-norm-a "accumulator" nil)))
     (4 (ts-product-clock-guard-defined '(64 64) (list (ts-norm-a "product" nil) (ts-norm-a "accumulator" nil))))
     (otherwise (ts-head-clock-sized 64 (ts-mp-mac nil)))))))
(defun ts-fm-acc-side (pc age actual)
 (case age (2 (if actual (ts-norm-a "accumulator" t) 0))
    (3 (ts-norm-a "accumulator" actual))
    (4 (if actual (ts-mp-mac t) (s14-public-limit-term 64 (svex-call '+ (list (ts-norm-a "accumulator" nil) (ts-norm-a "product" nil))))))
    ((5 6) (ts-mp-mac actual))
    (otherwise (if actual (ts-norm-a (if (equal pc 81) "a_q" "b_q") t) (ts-mp-mac nil)))))
(defun ts-fm-port (pc age dsp high a actual)
 (ts-qd-selected (ts-fm-guard pc age) (if dsp (if actual (ts-factor-dsp high a t) (ts-fm-bits pc high a)) (ts-fm-acc-side pc age actual))))
(ts-factor-compare (ts-fm-port 78 2 t nil nil t) (ts-fm-port 78 2 t nil nil nil) ts-fm-78-lo-b)
(ts-factor-compare (ts-fm-port 78 2 t t nil t) (ts-fm-port 78 2 t t nil nil) ts-fm-78-hi-b)
(ts-factor-compare (ts-fm-port 78 2 t nil t t) (ts-fm-port 78 2 t nil t nil) ts-fm-78-lo-a)
(ts-factor-compare (ts-fm-port 78 2 t t t t) (ts-fm-port 78 2 t t t nil) ts-fm-78-hi-a)
(ts-factor-compare (ts-fm-port 78 2 nil nil nil t) (ts-fm-port 78 2 nil nil nil nil) ts-fm-78-age-2)
(ts-factor-compare (ts-fm-port 78 3 nil nil nil t) (ts-fm-port 78 3 nil nil nil nil) ts-fm-78-age-3)
(ts-factor-compare (ts-fm-port 78 4 nil nil nil t) (ts-fm-port 78 4 nil nil nil nil) ts-fm-78-age-4)
(ts-factor-compare (ts-fm-port 78 5 nil nil nil t) (ts-fm-port 78 5 nil nil nil nil) ts-fm-78-age-5)
(ts-factor-compare (ts-fm-port 78 6 nil nil nil t) (ts-fm-port 78 6 nil nil nil nil) ts-fm-78-age-6)
(ts-factor-compare (ts-fm-port 78 7 nil nil nil t) (ts-fm-port 78 7 nil nil nil nil) ts-fm-78-age-7)
(ts-factor-compare (ts-fm-port 79 2 t nil nil t) (ts-fm-port 79 2 t nil nil nil) ts-fm-79-lo-b)
(ts-factor-compare (ts-fm-port 79 2 t t nil t) (ts-fm-port 79 2 t t nil nil) ts-fm-79-hi-b)
(ts-factor-compare (ts-fm-port 79 2 t nil t t) (ts-fm-port 79 2 t nil t nil) ts-fm-79-lo-a)
(ts-factor-compare (ts-fm-port 79 2 t t t t) (ts-fm-port 79 2 t t t nil) ts-fm-79-hi-a)
(ts-factor-compare (ts-fm-port 79 2 nil nil nil t) (ts-fm-port 79 2 nil nil nil nil) ts-fm-79-age-2)
(ts-factor-compare (ts-fm-port 79 3 nil nil nil t) (ts-fm-port 79 3 nil nil nil nil) ts-fm-79-age-3)
(ts-factor-compare (ts-fm-port 79 4 nil nil nil t) (ts-fm-port 79 4 nil nil nil nil) ts-fm-79-age-4)
(ts-factor-compare (ts-fm-port 79 5 nil nil nil t) (ts-fm-port 79 5 nil nil nil nil) ts-fm-79-age-5)
(ts-factor-compare (ts-fm-port 79 6 nil nil nil t) (ts-fm-port 79 6 nil nil nil nil) ts-fm-79-age-6)
(ts-factor-compare (ts-fm-port 79 7 nil nil nil t) (ts-fm-port 79 7 nil nil nil nil) ts-fm-79-age-7)
(ts-factor-compare (ts-fm-port 81 2 t nil nil t) (ts-fm-port 81 2 t nil nil nil) ts-fm-81-lo-b)
(ts-factor-compare (ts-fm-port 81 2 t t nil t) (ts-fm-port 81 2 t t nil nil) ts-fm-81-hi-b)
(ts-factor-compare (ts-fm-port 81 2 t nil t t) (ts-fm-port 81 2 t nil t nil) ts-fm-81-lo-a)
(ts-factor-compare (ts-fm-port 81 2 t t t t) (ts-fm-port 81 2 t t t nil) ts-fm-81-hi-a)
(ts-factor-compare (ts-fm-port 81 2 nil nil nil t) (ts-fm-port 81 2 nil nil nil nil) ts-fm-81-age-2)
(ts-factor-compare (ts-fm-port 81 3 nil nil nil t) (ts-fm-port 81 3 nil nil nil nil) ts-fm-81-age-3)
(ts-factor-compare (ts-fm-port 81 4 nil nil nil t) (ts-fm-port 81 4 nil nil nil nil) ts-fm-81-age-4)
(ts-factor-compare (ts-fm-port 81 5 nil nil nil t) (ts-fm-port 81 5 nil nil nil nil) ts-fm-81-age-5)
(ts-factor-compare (ts-fm-port 81 6 nil nil nil t) (ts-fm-port 81 6 nil nil nil nil) ts-fm-81-age-6)
(ts-factor-compare (ts-fm-port 81 7 nil nil nil t) (ts-fm-port 81 7 nil nil nil nil) ts-fm-81-age-7)

(local (defthmd ts-fm-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-fm-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-fm-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-fm-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))

(local (defthmd ts-fm-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fm-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fm-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-fm-known-equality m5d-vg-all ts-fm-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))



(defun ts-fm-inputs-p (pc env)
 (and (unsigned-byte-p (ts-fm-width pc t) (svex-eval (ts-fm-input pc t) env))
      (unsigned-byte-p (ts-fm-width pc nil) (svex-eval (ts-fm-input pc nil) env))))
(local (defthmd ts-fm-guard-at-issue
 (implies (and (member-equal pc *ts-fm-multiplies*) (ts-factor-clock-p pc 2 env) (ts-fm-inputs-p pc env))
   (equal (svex-eval (ts-fm-guard pc 2) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fm-guard ts-fm-inputs-p ts-fm-width ts-fm-cursor-value ts-product-clock-defined-size-makes-the-test-true
  m5d-vg-all ts-fm-eval-bitand ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e equal) (:e consp)
  (:e integerp) (:e natp) (:e 4vec-bitand) (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-four-checked-captures
 (implies (and (member-equal pc *ts-fm-multiplies*) (booleanp high) (booleanp a))
  (equal (svex-eval (ts-fm-port pc 2 t high a t) env) (svex-eval (ts-fm-port pc 2 t high a nil) env)))
 :hints (("Goal" :use (ts-fm-78-lo-a ts-fm-78-lo-b ts-fm-78-hi-a ts-fm-78-hi-b ts-fm-79-lo-a ts-fm-79-lo-b ts-fm-79-hi-a ts-fm-79-hi-b ts-fm-81-lo-a ts-fm-81-lo-b ts-fm-81-hi-a ts-fm-81-hi-b)
  :in-theory (union-theories '(member-equal booleanp car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-the-dsp-inputs-capture-the-physical-bits
 (implies (and (member-equal pc *ts-fm-multiplies*) (booleanp high) (booleanp a) (ts-fm-inputs-p pc env) (ts-factor-clock-p pc 2 env))
  (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-fm-bits pc high a) env)))
 :hints (("Goal" :use (ts-fm-guard-at-issue ts-fm-four-checked-captures
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fm-guard pc 2)) (rhs (ts-factor-dsp high a t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fm-guard pc 2)) (rhs (ts-fm-bits pc high a))))
  :in-theory (union-theories '(ts-fm-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fm-value (pc a env) (let ((v (svex-eval (ts-fm-input pc a) env))) (if (equal pc 78) (logext 40 v) v)))
(local (defthmd ts-fm-factor-is-numeric
 (implies (and (booleanp a) (ts-fm-inputs-p pc env))
   (and (integerp (ts-fm-value pc a env)) (equal (svex-eval (ts-fm-factor pc a) env) (ts-fm-value pc a env))))
 :hints (("Goal" :cases ((equal a t)) :in-theory (union-theories '(ts-fm-inputs-p ts-fm-factor ts-fm-value ts-fm-numeric-sign (:t logext)
       acl2::unsigned-byte-p-forward booleanp (:e posp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fm-the-three-swiglu-multiplies-capture-the-issued-operands-in-both-dsps
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-fm-multiplies*) (ts-qn-bits-p p) (ts-factor-clock-p pc 2 env) (ts-fm-inputs-p pc env))
    (ts-factor-latched-p (ts-fm-value pc t env) (ts-fm-value pc nil env) next)))
 :hints (("Goal" :use ((:instance ts-fm-sliced-high-keeps-its-sign (x (ts-fm-value pc t (ts-qn-env p prior)))))
     :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock
         ts-fm-the-dsp-inputs-capture-the-physical-bits ts-fm-bits ts-fm-factor-is-numeric ts-fm-numeric-limit ts-fm-numeric-sign ts-fm-eval-slice
         (:t loghead) (:t logext) (:e booleanp) (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fm-program-counter-is-a-general-multiply
 (implies (member-equal pc *ts-fm-multiplies*) (member-equal pc *ts-gm-program-counters*))
 :hints (("Goal" :in-theory (enable member-equal)))))
(defthmd ts-fm-the-fitted-dsps-produce-the-signed-swiglu-product
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-fm-multiplies*) (ts-qn-bits-p p) (ts-factor-clock-p pc 2 env)
                (ts-factor-clock-p pc 3 next) (ts-fm-inputs-p pc env))
     (equal (svex-eval (ts-norm-a "product" t) next)
       (loghead 64 (* (logext 47 (ts-fm-value pc t env)) (logext 33 (ts-fm-value pc nil env)))))))
 :hints (("Goal" :use (ts-fm-the-three-swiglu-multiplies-capture-the-issued-operands-in-both-dsps
        ts-fm-program-counter-is-a-general-multiply
        (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product (env (ts-factor-rising-env p q prior))
          (x (ts-fm-value pc t (ts-qn-env p prior))) (y (ts-fm-value pc nil (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-fm-factor-is-numeric (:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-fm-ready-p (pc age env)
 (case age (2 (ts-fm-inputs-p pc env)) (3 (unsigned-byte-p 64 (svex-eval (ts-norm-a "accumulator" nil) env)))
      (4 (and (unsigned-byte-p 64 (svex-eval (ts-norm-a "accumulator" nil) env)) (unsigned-byte-p 64 (svex-eval (ts-norm-a "product" nil) env))))
      (otherwise (unsigned-byte-p 64 (svex-eval (ts-mp-mac nil) env)))))
(local (defthmd ts-fm-the-scalar-write-controls-follow-the-pc
 (implies (and (member-equal pc *ts-fm-multiplies*) (member-equal age '(2 3 4 5 6 7)))
  (equal (svex-eval (ts-fm-port pc age nil nil nil t) env) (svex-eval (ts-fm-port pc age nil nil nil nil) env)))
 :hints (("Goal" :use (ts-fm-78-age-2 ts-fm-78-age-3 ts-fm-78-age-4 ts-fm-78-age-5 ts-fm-78-age-6 ts-fm-78-age-7 ts-fm-79-age-2 ts-fm-79-age-3 ts-fm-79-age-4 ts-fm-79-age-5 ts-fm-79-age-6 ts-fm-79-age-7 ts-fm-81-age-2 ts-fm-81-age-3 ts-fm-81-age-4 ts-fm-81-age-5 ts-fm-81-age-6 ts-fm-81-age-7)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-legal-clock-establishes-the-side-guard
 (implies (and (member-equal pc *ts-fm-multiplies*) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env) (ts-fm-ready-p pc age env))
   (equal (svex-eval (ts-fm-guard pc age) env) 1))
 :hints (("Goal" :use (ts-fm-guard-at-issue)
    :in-theory (union-theories '(ts-fm-guard ts-fm-cursor-value ts-fm-ready-p ts-fm-inputs-p ts-fm-width ts-product-clock-defined-size-makes-the-test-true
     ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p m5d-vg-all ts-fm-eval-bitand ts-row-eval-of-integer
     member-equal (:e integer-listp) (:e integerp) (:e natp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar
 (implies (and (member-equal pc *ts-fm-multiplies*) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env) (ts-fm-ready-p pc age env))
  (equal (svex-eval (ts-fm-acc-side pc age t) env) (svex-eval (ts-fm-acc-side pc age nil) env)))
 :hints (("Goal" :use (ts-fm-the-scalar-write-controls-follow-the-pc ts-fm-legal-clock-establishes-the-side-guard
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fm-guard pc age)) (rhs (ts-fm-acc-side pc age t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fm-guard pc age)) (rhs (ts-fm-acc-side pc age nil))))
    :in-theory (union-theories '(ts-fm-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fm-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-fm-adjacent
 (implies (natp i)
   (equal (ts-mp-env-at (1+ i) pins prior) (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-fm-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-clocked-mac
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                  (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock
     (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-numeric-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))

(local (defthmd ts-fm-register-observations-follow-the-previous-write
 (implies (and (member-equal name '("accumulator" "product" "a_q" "b_q")) (natp i) (ts-qn-bits-p (nth i pins)))
    (equal (svex-eval (ts-norm-a name nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-norm-a name t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fm-adjacent (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path (cons "core" name))
      (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
  :in-theory (union-theories '(ts-norm-a ts-mp-env-at (:e ts-head-weight-path-compatible-p) member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-mac-follows-the-previous-write
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
  (equal (svex-eval (ts-mp-mac nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-mp-mac t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fm-adjacent (:instance ts-fm-clocked-mac (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
     :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fm-product (pc env) (loghead 64 (* (logext 47 (ts-fm-value pc t env)) (logext 33 (ts-fm-value pc nil env)))))
(local (defthmd ts-fm-product-width
 (unsigned-byte-p 64 (ts-fm-product pc env))
 :hints (("Goal" :in-theory (enable ts-fm-product)))))
(defun ts-fm-aligned-p (n pc pins prior)
 (if (zp n) (and (member-equal pc *ts-fm-multiplies*) (ts-fm-inputs-p pc (ts-mp-env-at 0 pins prior)) (ts-factor-clock-p pc 2 (ts-mp-env-at 0 pins prior)))
   (and (ts-qn-bits-p (nth (1- n) pins)) (ts-factor-clock-p pc (+ 2 n) (ts-mp-env-at n pins prior)) (ts-fm-aligned-p (1- n) pc pins prior))))
(local (defthmd ts-fm-first-two-edges-produce-the-product-with-a-zero-accumulator
 (let ((product (ts-fm-product pc (ts-mp-env-at 0 pins prior))))
  (implies (ts-fm-aligned-p 2 pc pins prior)
    (and (equal (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 2 pins prior)) product)
         (equal (svex-eval (ts-norm-a "accumulator" nil) (ts-mp-env-at 2 pins prior)) 0))))
 :hints (("Goal" :use ((:instance ts-fm-product-width (env (ts-mp-env-at 0 pins prior))) (:instance ts-fm-the-fitted-dsps-produce-the-signed-swiglu-product (p (nth 0 pins)) (q (nth 1 pins)) (prior (ts-mp-state-at 0 pins prior)))
      (:instance ts-fm-adjacent (i 0))
      (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 2) (env (ts-mp-env-at 0 pins prior)))
      (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 3) (env (ts-mp-env-at 1 pins prior)))
      (:instance ts-fm-register-observations-follow-the-previous-write (name "accumulator") (i 0))
      (:instance ts-fm-register-observations-follow-the-previous-write (name "accumulator") (i 1))
      (:instance ts-fm-register-observations-follow-the-previous-write (name "product") (i 1)))
   :in-theory (union-theories '(ts-fm-product ts-fm-aligned-p ts-mp-env-at ts-fm-acc-side ts-fm-ready-p ts-row-eval-of-integer
     bitops::unsigned-byte-p-of-loghead (:e member-equal) (:e natp) (:e integerp) (:e zp) (:e nfix) (:e unsigned-byte-p) (:e <) (:e binary-+) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fm-ready-at-the-product-add
 (implies (ts-fm-aligned-p 2 pc pins prior)
   (and (member-equal pc *ts-fm-multiplies*) (ts-factor-clock-p pc 4 (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :expand ((ts-fm-aligned-p 2 pc pins prior) (ts-fm-aligned-p 1 pc pins prior) (ts-fm-aligned-p 0 pc pins prior)) :in-theory (union-theories '(ts-fm-aligned-p (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-fm-the-three-swiglu-products-retire-to-their-designated-scalar
 (let* ((env (ts-mp-env-at 0 pins prior)) (at (ts-mp-env-at 5 pins prior)) (product (ts-fm-product pc env)))
  (implies (ts-fm-aligned-p 5 pc pins prior)
     (equal (svex-eval (ts-norm-a (if (equal pc 81) "a_q" "b_q") t) at) product)))
 :hints (("Goal" :use (ts-fm-ready-at-the-product-add (:instance ts-fm-product-width (env (ts-mp-env-at 0 pins prior))) ts-fm-first-two-edges-produce-the-product-with-a-zero-accumulator
   (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 4) (env (ts-mp-env-at 2 pins prior)))
   (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 5) (env (ts-mp-env-at 3 pins prior)))
   (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 6) (env (ts-mp-env-at 4 pins prior)))
   (:instance ts-fm-swiglu-clears-the-accumulator-adds-the-product-and-retires-to-the-selected-scalar (age 7) (env (ts-mp-env-at 5 pins prior)))
   (:instance ts-fm-mac-follows-the-previous-write (i 2))
   (:instance ts-fm-mac-follows-the-previous-write (i 3))
   (:instance ts-fm-mac-follows-the-previous-write (i 4)))
  :expand ((:free (anypc) (ts-fm-aligned-p 0 anypc pins prior)) (:free (anypc) (ts-fm-aligned-p 1 anypc pins prior)) (:free (anypc) (ts-fm-aligned-p 2 anypc pins prior)) (:free (anypc) (ts-fm-aligned-p 3 anypc pins prior)) (:free (anypc) (ts-fm-aligned-p 4 anypc pins prior)) (:free (anypc) (ts-fm-aligned-p 5 anypc pins prior)))
  :in-theory (union-theories '(ts-fm-aligned-p ts-fm-acc-side ts-fm-ready-p ts-fm-numeric-add ts-fm-numeric-limit ts-row-eval-of-integer
     acl2::unsigned-byte-p-forward acl2::loghead-identity (:e zp) (:e natp) (:e unsigned-byte-p) (:e integerp) (:e member-equal)
       (:e binary-+) unicity-of-0 fix-of-number (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
