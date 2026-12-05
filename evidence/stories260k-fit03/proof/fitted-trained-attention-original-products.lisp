; Follow both original operands through the split attention multipliers and the carried sum into the physical accumulator.
(in-package "SV")
(include-book "fitted-trained-attention-working-memory-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-adp-bank (v acc) (if acc (if v :att :score) (if v :prob :q)))
(defun ts-adp-width (v acc) (if acc (if v 56 40) (if v 32 40)))
(defun ts-adp-port-word (v acc) (ts-ard-bus (ts-adp-bank v acc)))
(defun ts-adp-signed (v acc) (svex-call 'signx (list (ts-adp-width v acc) (ts-adp-port-word v acc))))
; At issue 51 the mapped accumulator mux also reads bit 0 of ss_operand.
; Four-valued evaluation can leave bit 0 unknown if that saved bit is unknown.
(defun ts-adp-qualified-guard (v acc)
 (let ((base (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) 2)
         (ts-head-clock-sized (ts-adp-width v acc) (ts-adp-port-word v acc))))))
   (if (and v acc) (m5d-vg-all (list base (ts-head-clock-sized 1 (s14-public-limit-term 1 (ts-rms-ss t nil))))) base)))
(defun ts-adp-d (v acc high)
 (let ((x (ts-adp-signed v acc)))
 (cond (acc (s14-public-limit-term 64 x))
       (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 x))))))
       (t (s14-public-limit-term 26 x)))))
(defun ts-adp-qualified-port (v acc high actual)
 (ts-qd-selected (ts-adp-qualified-guard v acc)
    (if actual (if acc (ts-norm-a "accumulator" t) (ts-factor-dsp high t t)) (ts-adp-d v acc high))))
(ts-factor-compare (ts-adp-qualified-port nil nil nil t) (ts-adp-qualified-port nil nil nil nil) ts-adp-qualified-key-lo)
(ts-factor-compare (ts-adp-qualified-port nil nil t t) (ts-adp-qualified-port nil nil t nil) ts-adp-qualified-key-hi)
(ts-factor-compare (ts-adp-qualified-port nil t nil t) (ts-adp-qualified-port nil t nil nil) ts-adp-qualified-key-acc)
(ts-factor-compare (ts-adp-qualified-port t nil nil t) (ts-adp-qualified-port t nil nil nil) ts-adp-qualified-value-lo)
(ts-factor-compare (ts-adp-qualified-port t nil t t) (ts-adp-qualified-port t nil t nil) ts-adp-qualified-value-hi)
(ts-factor-compare (ts-adp-qualified-port t t nil t) (ts-adp-qualified-port t t nil nil) ts-adp-qualified-value-acc)

(local (defthmd ts-adp-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-adp-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-adp-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-adp-known-equality m5d-vg-all ts-adp-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-adp-cursor-issue
 (implies (ts-factor-clock-p (ts-krd-pc v) 2 env) (equal (svex-eval (ts-factor-cursor (ts-krd-pc v) 2) env) 1))
 :hints (("Goal" :use ((:instance ts-adp-cursor-value (pc (ts-krd-pc v)) (age 2)))
    :in-theory (union-theories '(ts-krd-pc (:e natp)) (theory 'minimal-theory))))))
(local (defthmd ts-adp-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-adp-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-adp-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(defun ts-adp-sized-p (v acc env)
 (and (unsigned-byte-p (ts-adp-width v acc) (svex-eval (ts-adp-port-word v acc) env))
      (or (not v) (not acc) (unsigned-byte-p 1 (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))))
(local (defthmd ts-adp-ready
 (implies (and (ts-factor-clock-p (ts-krd-pc v) 2 env) (ts-adp-sized-p v acc env))
    (equal (svex-eval (ts-adp-qualified-guard v acc) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-adp-qualified-guard ts-adp-sized-p ts-adp-width ts-adp-cursor-issue
   ts-product-clock-defined-size-makes-the-test-true ts-adp-eval-bitand m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
    (:e natp) (:e integerp) (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-adp-cones
 (implies (and (booleanp v) (booleanp acc) (booleanp high) (not (and acc high)))
  (equal (svex-eval (ts-adp-qualified-port v acc high t) env) (svex-eval (ts-adp-qualified-port v acc high nil) env)))
 :hints (("Goal" :cases (v acc high) :use (ts-adp-qualified-key-lo ts-adp-qualified-key-hi ts-adp-qualified-key-acc
    ts-adp-qualified-value-lo ts-adp-qualified-value-hi ts-adp-qualified-value-acc) :in-theory (union-theories '(booleanp) (theory 'minimal-theory))))))
(local (defthmd ts-adp-by-port
 (implies (and (booleanp v) (booleanp acc) (booleanp high) (not (and acc high))
      (ts-factor-clock-p (ts-krd-pc v) 2 env) (ts-adp-sized-p v acc env))
   (equal (svex-eval (if acc (ts-norm-a "accumulator" t) (ts-factor-dsp high t t)) env)
          (svex-eval (ts-adp-d v acc high) env)))
 :hints (("Goal" :use (ts-adp-cones ts-adp-ready)
    :in-theory (union-theories '(ts-adp-qualified-port ts-adp-select-true) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-adp-shift-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))
(defun ts-adp-source-value (v acc env)
 (logext (ts-adp-width v acc) (svex-eval (ts-adp-port-word v acc) env)))
(defthmd ts-adp-attention-issues-its-physical-accumulator-and-split-multiplier-inputs
 (let ((x (ts-adp-source-value v acc env)))
 (implies (and (booleanp v) (booleanp acc) (booleanp high) (not (and acc high))
      (ts-factor-clock-p (ts-krd-pc v) 2 env) (ts-adp-sized-p v acc env))
   (equal (svex-eval (if acc (ts-norm-a "accumulator" t) (ts-factor-dsp high t t)) env)
          (cond (acc (loghead 64 x)) (high (loghead 27 (logext 21 (logtail 26 x)))) (t (loghead 26 x))))))
 :hints (("Goal" :use (ts-adp-by-port (:instance ts-adp-shift-sign (x (ts-adp-source-value v acc env))))
  :in-theory (union-theories '(ts-adp-d ts-adp-signed ts-adp-source-value ts-adp-sized-p ts-adp-width
       ts-adp-numeric-sign ts-adp-eval-slice ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward (:t logext) (:t loghead)
       (:e natp) (:e posp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-adp-site (v acc) (if acc (if v :value-sum :score) (if v :probability :query)))
(defun ts-adp-original (v acc head col inner prior)
 (ts-ard-word (ts-adp-bank v acc) (ts-ard-index (ts-adp-site v acc) head col inner) prior))
(defun ts-adp-before-issue (r h prior) (ts-row-state-after (ts-row-state-after prior r) h))
(local (defthmd ts-adp-banks (equal (ts-ard-bank (ts-adp-site v acc)) (ts-adp-bank v acc))
 :hints (("Goal" :in-theory (enable ts-adp-site ts-adp-bank ts-ard-bank)))))
(defthmd ts-adp-arithmetic-reads-the-original-query-probability-score-or-attention-word
 (implies (ts-ard-read-p (ts-adp-site v acc) (ts-krd-pc v) head col inner r h prior)
  (equal (svex-eval (ts-adp-port-word v acc) (ts-qn-env issue (ts-adp-before-issue r h prior)))
         (ts-adp-original v acc head col inner prior)))
 :hints (("Goal" :use ((:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word
    (site (ts-adp-site v acc)) (pc (ts-krd-pc v)))) :in-theory (union-theories '(ts-adp-before-issue ts-adp-banks
    ts-adp-original ts-adp-port-word ts-factor-rising-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-adp-read-p (v acc head col inner r h issue prior)
 (and (booleanp v) (booleanp acc) (ts-qn-bits-p issue)
      (ts-ard-read-p (ts-adp-site v acc) (ts-krd-pc v) head col inner r h prior)
      (let ((env (ts-qn-env issue (ts-adp-before-issue r h prior))))
        (and (ts-factor-clock-p (ts-krd-pc v) 2 env) (or (not v) (not acc) (unsigned-byte-p 1 (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))))
      (unsigned-byte-p (ts-adp-width v acc) (ts-adp-original v acc head col inner prior))))
(local (defthmd ts-adp-arithmetic-ready
 (let ((env (ts-qn-env issue (ts-adp-before-issue r h prior))))
 (implies (ts-adp-read-p v acc head col inner r h issue prior)
  (and (ts-adp-sized-p v acc env) (equal (ts-adp-source-value v acc env)
      (logext (ts-adp-width v acc) (ts-adp-original v acc head col inner prior))))))
 :hints (("Goal" :use (ts-adp-arithmetic-reads-the-original-query-probability-score-or-attention-word)
   :in-theory (union-theories '(ts-adp-sized-p ts-adp-source-value ts-adp-read-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-adp-saved-acc
 (implies (ts-qn-bits-p p)
  (equal (svex-eval (ts-norm-a "accumulator" nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-norm-a "accumulator" t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (path '("core" . "accumulator")) (width 64)))
  :in-theory (union-theories '(ts-norm-a (:e ts-head-weight-path-compatible-p) (:e natp) (:e cons)) (theory 'minimal-theory))))))
(defthmd ts-adp-the-two-attention-accumulators-latch-the-original-signed-working-memory-word
 (let* ((before (ts-adp-before-issue r h prior)) (word (ts-adp-original v t head col inner prior)))
 (implies (ts-adp-read-p v t head col inner r h issue prior)
   (equal (svex-eval (ts-norm-a "accumulator" nil) (ts-factor-rising-env issue next before)) (loghead 64 (logext (ts-adp-width v t) word)))))
 :hints (("Goal" :use ((:instance ts-adp-arithmetic-ready (acc t))
     (:instance ts-adp-attention-issues-its-physical-accumulator-and-split-multiplier-inputs
      (acc t) (high nil) (env (ts-qn-env issue (ts-adp-before-issue r h prior)))))
   :in-theory (union-theories '(ts-adp-read-p ts-adp-saved-acc (:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-adp-saved-a
 (let* ((before (ts-adp-before-issue r h prior)) (x (logext (ts-adp-width v nil) (ts-adp-original v nil head col inner prior))))
 (implies (and (ts-adp-read-p v nil head col inner r h issue prior) (booleanp high))
   (equal (svex-eval (ts-factor-dsp high t nil) (ts-factor-rising-env issue next before))
      (if high (loghead 27 (logext 21 (logtail 26 x))) (loghead 26 x)))))
 :hints (("Goal" :use ((:instance ts-adp-arithmetic-ready (acc nil))
     (:instance ts-adp-attention-issues-its-physical-accumulator-and-split-multiplier-inputs
      (acc nil) (env (ts-qn-env issue (ts-adp-before-issue r h prior)))))
   :in-theory (union-theories '(ts-adp-read-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock (:e booleanp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-adp-sign-extensions
 (and (equal (logext 47 (logext 40 x)) (logext 40 x)) (equal (logext 47 (logext 32 x)) (logext 32 x))
      (equal (logext 33 (logext 16 y)) (logext 16 y))) :rule-classes nil))
(defun ts-adp-product-p (v head col inner ell r h issue prior)
 (and (ts-adp-read-p v nil head col inner r h issue prior)
      (ts-kbus-read-p v head col inner ell r h prior)
      (unsigned-byte-p 16 (ts-kbus-original v head col inner ell prior))))
(local (defthmd ts-adp-latched
 (let* ((before (ts-adp-before-issue r h prior)) (env (ts-factor-rising-env issue next before))
        (x (logext (ts-adp-width v nil) (ts-adp-original v nil head col inner prior)))
        (y (logext 16 (ts-kbus-original v head col inner ell prior))))
  (implies (ts-adp-product-p v head col inner ell r h issue prior) (ts-factor-latched-p x y env)))
 :hints (("Goal" :use ((:instance ts-adp-saved-a (high nil)) (:instance ts-adp-saved-a (high t))
   (:instance ts-kbus-the-multiplier-captures-the-original-key-or-value-for-this-attention-head-and-position (high nil))
   (:instance ts-kbus-the-multiplier-captures-the-original-key-or-value-for-this-attention-head-and-position (high t))
   (:instance ts-adp-sign-extensions (y (ts-kbus-original v head col inner ell prior))))
  :in-theory (union-theories '(ts-factor-latched-p ts-adp-product-p ts-adp-read-p ts-adp-before-issue (:e booleanp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-adp-product (v head col inner ell prior)
  (loghead 64 (* (logext (ts-adp-width v nil) (ts-adp-original v nil head col inner prior))
                 (logext 16 (ts-kbus-original v head col inner ell prior)))))
(defthmd ts-adp-the-four-attention-clocks-multiply-the-original-query-and-key-or-probability-and-value
 (let* ((before (ts-adp-before-issue r h prior)) (env (ts-factor-rising-env issue next before)))
  (implies (and (ts-adp-product-p v head col inner ell r h issue prior) (ts-factor-clock-p (ts-krd-pc v) 3 env))
   (equal (svex-eval (ts-norm-a "product" t) env) (ts-adp-product v head col inner ell prior))))
 :hints (("Goal" :use (ts-adp-latched (:instance ts-adp-sign-extensions (x (ts-adp-original v nil head col inner prior))
       (y (ts-kbus-original v head col inner ell prior)))
    (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product (pc (ts-krd-pc v))
       (env (ts-factor-rising-env issue next (ts-adp-before-issue r h prior)))
       (x (logext (ts-adp-width v nil) (ts-adp-original v nil head col inner prior))) (y (logext 16 (ts-kbus-original v head col inner ell prior)))))
   :in-theory (union-theories '(ts-adp-product ts-adp-width ts-krd-pc (:e member-equal) (:t logext))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
