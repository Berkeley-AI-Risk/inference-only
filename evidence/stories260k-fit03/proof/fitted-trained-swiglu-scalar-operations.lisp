; Follow the SwiGLU absolute value, sign selection and denominator addition through scalar retirement.
(in-package "SV")
(include-book "fitted-trained-swiglu-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-fv-e (next) (ts-launch-word 32 '("core" . "e_operand") next))
(defun ts-fv-gate () (ts-fr-output :gate))
(defun ts-fv-signed (width form) (s14-public-limit-term 64 (svex-call 'signx (list width form))))
(defun ts-fv-expected (pc)
 (let ((g (ts-fv-signed 40 (ts-fv-gate))) (e (ts-fv-signed 32 (ts-fv-e nil))))
  (case pc (75 (ts-qd-mag g))
           (77 (ts-slow-select (ts-qd-signed-bit g) e 1073741824))
           (otherwise (s14-public-limit-term 64 (svex-call '+ (list 1073741824 e)))))))
(defun ts-fv-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age)
   (if (equal age 2) (m5d-vg-all (list (if (equal pc 80) 1 (ts-head-clock-sized 40 (ts-fv-gate)))
            (if (equal pc 75) 1 (ts-head-clock-sized 32 (ts-fv-e nil))))) (ts-head-clock-sized 64 (ts-fa-simple nil))))))
(defun ts-fv-side (pc age actual)
 (case age (2 (if actual (ts-fa-simple t) (ts-fv-expected pc)))
           (7 (if actual (ts-norm-a "a_q" t) (ts-fa-simple nil)))
           (otherwise (ts-fa-simple actual))))
(defun ts-fv-port (pc age actual) (ts-qd-selected (ts-fv-guard pc age) (ts-fv-side pc age actual)))
(ts-factor-compare (ts-fv-port 75 2 t) (ts-fv-port 75 2 nil) ts-fv-75-age-2)
(ts-factor-compare (ts-fv-port 75 3 t) (ts-fv-port 75 3 nil) ts-fv-75-age-3)
(ts-factor-compare (ts-fv-port 75 4 t) (ts-fv-port 75 4 nil) ts-fv-75-age-4)
(ts-factor-compare (ts-fv-port 75 5 t) (ts-fv-port 75 5 nil) ts-fv-75-age-5)
(ts-factor-compare (ts-fv-port 75 6 t) (ts-fv-port 75 6 nil) ts-fv-75-age-6)
(ts-factor-compare (ts-fv-port 75 7 t) (ts-fv-port 75 7 nil) ts-fv-75-age-7)
(ts-factor-compare (ts-fv-port 77 2 t) (ts-fv-port 77 2 nil) ts-fv-77-age-2)
(ts-factor-compare (ts-fv-port 77 3 t) (ts-fv-port 77 3 nil) ts-fv-77-age-3)
(ts-factor-compare (ts-fv-port 77 4 t) (ts-fv-port 77 4 nil) ts-fv-77-age-4)
(ts-factor-compare (ts-fv-port 77 5 t) (ts-fv-port 77 5 nil) ts-fv-77-age-5)
(ts-factor-compare (ts-fv-port 77 6 t) (ts-fv-port 77 6 nil) ts-fv-77-age-6)
(ts-factor-compare (ts-fv-port 77 7 t) (ts-fv-port 77 7 nil) ts-fv-77-age-7)
(ts-factor-compare (ts-fv-port 80 2 t) (ts-fv-port 80 2 nil) ts-fv-80-age-2)
(ts-factor-compare (ts-fv-port 80 3 t) (ts-fv-port 80 3 nil) ts-fv-80-age-3)
(ts-factor-compare (ts-fv-port 80 4 t) (ts-fv-port 80 4 nil) ts-fv-80-age-4)
(ts-factor-compare (ts-fv-port 80 5 t) (ts-fv-port 80 5 nil) ts-fv-80-age-5)
(ts-factor-compare (ts-fv-port 80 6 t) (ts-fv-port 80 6 nil) ts-fv-80-age-6)
(ts-factor-compare (ts-fv-port 80 7 t) (ts-fv-port 80 7 nil) ts-fv-80-age-7)

(local (defthmd ts-fv-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-fv-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-fv-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (defthmd ts-fv-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-fv-negate-a-word
 (implies (integerp (svex-eval a env))
     (equal (svex-eval (ts-qd-negate a) env) (loghead 64 (- (svex-eval a env)))))
 :hints (("Goal" :in-theory (enable ts-qd-negate s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-uminus 4vec-concat)))))
(local (fgl::def-fgl-thm ts-fv-numerator-top-bit-is-binary
 (bitp (loghead 1 (logtail 63 x))) :rule-classes nil))
(local (defthmd ts-fv-numerical-magnitude-form
 (implies (unsigned-byte-p 64 (svex-eval form env))
   (equal (svex-eval (ts-qd-mag form) env) (ts-qn-input-magnitude (svex-eval form env))))
 :hints (("Goal" :use ((:instance ts-qn-initial-value-bits (x (svex-eval form env)) (d 0))
       (:instance ts-fv-numerator-top-bit-is-binary (x (svex-eval form env)))
       (:instance ts-fv-select-on-a-bit (test (ts-qd-signed-bit form)) (yes (ts-qd-negate form)) (no form)))
    :in-theory (union-theories '(ts-qd-mag ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-fv-negate-a-word
         acl2::loghead-identity acl2::unsigned-byte-p-forward (:e natp) (:e equal))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-fv-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fv-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-fv-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-fv-known-equality m5d-vg-all ts-fv-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))



(defun ts-fv-inputs-p (pc env)
 (and (or (equal pc 80) (unsigned-byte-p 40 (svex-eval (ts-fv-gate) env)))
      (or (equal pc 75) (unsigned-byte-p 32 (svex-eval (ts-fv-e nil) env)))))
(defun ts-fv-active-p (pc age env)
 (and (member-equal pc '(75 77 80)) (member-equal age '(2 3 4 5 6 7)) (ts-factor-clock-p pc age env)
      (if (equal age 2) (ts-fv-inputs-p pc env) (unsigned-byte-p 64 (svex-eval (ts-fa-simple nil) env)))))
(local (defthmd ts-fv-guard-is-one-when-the-instruction-is-active
 (implies (ts-fv-active-p pc age env) (equal (svex-eval (ts-fv-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fv-active-p ts-fv-inputs-p ts-fv-guard ts-fv-cursor-value
     ts-product-clock-defined-size-makes-the-test-true ts-fv-eval-bitand m5d-vg-all ts-row-eval-of-integer
     member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e equal) (:e consp) (:e integerp) (:e natp) (:e 4vec-bitand))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fv-at-the-three-scalar-sites
 (implies (and (member-equal pc '(75 77 80)) (member-equal age '(2 3 4 5 6 7)))
  (equal (svex-eval (ts-fv-port pc age t) env) (svex-eval (ts-fv-port pc age nil) env)))
 :hints (("Goal" :use (ts-fv-75-age-2 ts-fv-75-age-3 ts-fv-75-age-4 ts-fv-75-age-5 ts-fv-75-age-6 ts-fv-75-age-7 ts-fv-77-age-2 ts-fv-77-age-3 ts-fv-77-age-4 ts-fv-77-age-5 ts-fv-77-age-6 ts-fv-77-age-7 ts-fv-80-age-2 ts-fv-80-age-3 ts-fv-80-age-4 ts-fv-80-age-5 ts-fv-80-age-6 ts-fv-80-age-7)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fv-the-three-scalar-instructions-capture-hold-and-write-their-data
 (implies (ts-fv-active-p pc age env)
   (equal (svex-eval (ts-fv-side pc age t) env) (svex-eval (ts-fv-side pc age nil) env)))
 :hints (("Goal" :use (ts-fv-guard-is-one-when-the-instruction-is-active ts-fv-at-the-three-scalar-sites
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fv-guard pc age)) (rhs (ts-fv-side pc age t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-fv-guard pc age)) (rhs (ts-fv-side pc age nil))))
     :in-theory (union-theories '(ts-fv-active-p ts-fv-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-fv-model (pc g e)
 (case pc (75 (abs (logext 40 g))) (77 (if (< (logext 40 g) 0) (logext 32 e) 1073741824)) (otherwise (+ 1073741824 (logext 32 e)))))
(local (defthmd ts-fv-numeric-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(local (defthmd ts-fv-widen-signed-input
 (implies (and (posp width) (integerp (svex-eval x env)))
   (equal (svex-eval (ts-fv-signed width x) env) (loghead 64 (logext width (svex-eval x env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-fv-signed ts-fv-numeric-limit ts-fv-numeric-sign (:t logext) (:e natp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-fv-signed-numeric-identities
 (let ((gate (loghead 64 (logext 40 g))) (e64 (loghead 64 (logext 32 e))))
  (and (equal (ts-qn-input-magnitude gate) (loghead 64 (ts-fv-model 75 g e)))
       (equal (loghead 1 (logtail 63 gate)) (if (< (logext 40 g) 0) 1 0))
       (equal (if (< (logext 40 g) 0) e64 1073741824) (loghead 64 (ts-fv-model 77 g e)))
       (equal (loghead 64 (+ 1073741824 e64)) (loghead 64 (ts-fv-model 80 g e))))) :rule-classes nil))
(defthmd ts-fv-the-absolute-value-sign-selection-and-denominator-add-match-signed-arithmetic
 (implies (and (member-equal pc '(75 77 80)) (ts-fv-inputs-p pc env))
   (equal (svex-eval (ts-fv-expected pc) env)
      (loghead 64 (ts-fv-model pc (svex-eval (ts-fv-gate) env) (svex-eval (ts-fv-e nil) env)))))
 :hints (("Goal" :use ((:instance ts-fv-signed-numeric-identities (g (svex-eval (ts-fv-gate) env)) (e (svex-eval (ts-fv-e nil) env))))
    :in-theory (union-theories '(ts-fv-inputs-p ts-fv-expected ts-fv-widen-signed-input ts-fv-numerical-magnitude-form ts-fv-select-on-a-bit
     ts-qd-signed-bit ts-draw-known-slice-is-loghead-of-logtail ts-fv-numeric-limit ts-fv-numeric-add ts-row-eval-of-integer
     acl2::unsigned-byte-p-forward bitops::unsigned-byte-p-of-loghead (:t loghead) (:t logext)
     member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e posp) (:e natp) (:e nfix) (:e integerp) (:e bitp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fv-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-fv-adjacent
 (implies (natp i)
   (equal (ts-mp-env-at (1+ i) pins prior) (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-fv-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fv-simple-follows-the-physical-clock
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)))
  (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at (1+ i) pins prior))
         (svex-eval (ts-fa-simple t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-fv-adjacent (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path '("core" . "simple_value"))
     (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-fa-simple ts-norm-a ts-mp-env-at (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun ts-fv-value (pc env) (loghead 64 (ts-fv-model pc (svex-eval (ts-fv-gate) env) (svex-eval (ts-fv-e nil) env))))
(local (defthmd ts-fv-model-word-is-64-bits (unsigned-byte-p 64 (ts-fv-value pc env))
 :hints (("Goal" :in-theory (enable ts-fv-value)))))
(defun ts-fv-aligned-p (n pc pins prior)
 (if (zp n) (and (member-equal pc '(75 77 80)) (ts-fv-inputs-p pc (ts-mp-env-at 0 pins prior)) (ts-factor-clock-p pc 2 (ts-mp-env-at 0 pins prior)))
  (and (ts-qn-bits-p (nth (1- n) pins)) (ts-factor-clock-p pc (+ 2 n) (ts-mp-env-at n pins prior)) (ts-fv-aligned-p (1- n) pc pins prior))))
(local (defthmd ts-fv-first-stage
 (implies (and (ts-fv-aligned-p 0 pc pins prior) (ts-qn-bits-p (nth 0 pins)))
  (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at 1 pins prior)) (ts-fv-value pc (ts-mp-env-at 0 pins prior))))
 :hints (("Goal" :use ((:instance ts-fv-the-absolute-value-sign-selection-and-denominator-add-match-signed-arithmetic (env (ts-mp-env-at 0 pins prior)))
    (:instance ts-fv-the-three-scalar-instructions-capture-hold-and-write-their-data (env (ts-mp-env-at 0 pins prior)) (age 2))
    (:instance ts-fv-simple-follows-the-physical-clock (i 0)))
   :expand ((ts-fv-aligned-p 0 pc pins prior))
   :in-theory (union-theories '(ts-fv-value ts-fv-active-p ts-fv-side (:e member-equal) (:e natp) (:e binary-+) (:e zp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fv-hold-stage
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (member-equal pc '(75 77 80)) (member-equal i '(1 2 3 4)) (ts-qn-bits-p (nth i pins))
         (ts-factor-clock-p pc (+ 2 i) env) (unsigned-byte-p 64 (svex-eval (ts-fa-simple nil) env)))
   (equal (svex-eval (ts-fa-simple nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-fa-simple nil) env))))
 :hints (("Goal" :use (ts-fv-simple-follows-the-physical-clock
    (:instance ts-fv-the-three-scalar-instructions-capture-hold-and-write-their-data (env (ts-mp-env-at i pins prior)) (age (+ 2 i))))
   :in-theory (union-theories '(ts-fv-active-p ts-fv-side member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e binary-+) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fv-all-three-swiglu-scalar-instructions-retire-the-reference-value
 (implies (ts-fv-aligned-p 5 pc pins prior)
   (equal (svex-eval (ts-norm-a "a_q" t) (ts-mp-env-at 5 pins prior)) (ts-fv-value pc (ts-mp-env-at 0 pins prior))))
 :hints (("Goal" :use (ts-fv-first-stage (:instance ts-fv-model-word-is-64-bits (env (ts-mp-env-at 0 pins prior)))
    (:instance ts-fv-hold-stage (i 1))
    (:instance ts-fv-hold-stage (i 2))
    (:instance ts-fv-hold-stage (i 3))
    (:instance ts-fv-hold-stage (i 4))
    (:instance ts-fv-the-three-scalar-instructions-capture-hold-and-write-their-data (age 7) (env (ts-mp-env-at 5 pins prior))))
   :expand ((:free (k) (ts-fv-aligned-p 0 k pins prior)) (:free (k) (ts-fv-aligned-p 1 k pins prior)) (:free (k) (ts-fv-aligned-p 2 k pins prior)) (:free (k) (ts-fv-aligned-p 3 k pins prior)) (:free (k) (ts-fv-aligned-p 4 k pins prior)) (:free (k) (ts-fv-aligned-p 5 k pins prior)))
   :in-theory (union-theories '(ts-fv-active-p ts-fv-side (:e zp) (:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
