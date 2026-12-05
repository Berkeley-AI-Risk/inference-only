; Trace the original selected signed score through both mapped multipliers and all eight clocks to the scalar write.
(in-package "SV")
(include-book "fitted-trained-attention-score-scaling-traversal" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-scm-bits (high a)
 (let ((x (svex-call 'signx (list 40 (ts-ard-bus :score)))))
  (cond ((not a) 11585)
        (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 x))))))
        (t (s14-public-limit-term 26 x)))))
(defun ts-scm-enable ()
 (m5d-vg-all (list (ts-gm-clock '(44) 2) (ts-head-clock-sized 40 (ts-ard-bus :score)))))
(defun ts-scm-port (high a actual)
 (ts-qd-selected (ts-scm-enable) (if actual (ts-factor-dsp high a t) (ts-scm-bits high a))))
(ts-factor-compare (ts-scm-port nil nil t) (ts-scm-port nil nil nil) ts-scm-lo-b)
(ts-factor-compare (ts-scm-port nil t t) (ts-scm-port nil t nil) ts-scm-lo-a)
(ts-factor-compare (ts-scm-port t nil t) (ts-scm-port t nil nil) ts-scm-hi-b)
(ts-factor-compare (ts-scm-port t t t) (ts-scm-port t t nil) ts-scm-hi-a)
(defun ts-scm-retire-guard (age)
 (m5d-vg-all (list (ts-gm-clock '(44) age)
   (if (equal age 4) (ts-product-clock-guard-defined '(64 64) (list (ts-norm-a "accumulator" nil) (ts-norm-a "product" nil)))
       (ts-head-clock-sized 64 (ts-rc-old :mul age))))))
(defun ts-scm-retire-port (age actual)
 (ts-qd-selected (ts-scm-retire-guard age) (if actual (ts-rc-actual :mul age) (ts-rc-expected :mul age))))
(ts-factor-compare (ts-scm-retire-port 2 t) (ts-scm-retire-port 2 nil) ts-scm-retire-2)
(ts-factor-compare (ts-scm-retire-port 3 t) (ts-scm-retire-port 3 nil) ts-scm-retire-3)
(ts-factor-compare (ts-scm-retire-port 4 t) (ts-scm-retire-port 4 nil) ts-scm-retire-4)
(ts-factor-compare (ts-scm-retire-port 5 t) (ts-scm-retire-port 5 nil) ts-scm-retire-5)
(ts-factor-compare (ts-scm-retire-port 6 t) (ts-scm-retire-port 6 nil) ts-scm-retire-6)
(ts-factor-compare (ts-scm-retire-port 7 t) (ts-scm-retire-port 7 nil) ts-scm-retire-7)

(local (defthmd ts-scm-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-scm-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-scm-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))


(local (defthmd ts-scm-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-scm-issue-enable
 (implies (and (ts-factor-clock-p 44 2 env) (unsigned-byte-p 40 (svex-eval (ts-ard-bus :score) env))) (equal (svex-eval (ts-scm-enable) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs '(44)) (pc 44) (age 2)))
  :in-theory (union-theories '(ts-scm-enable ts-product-clock-defined-size-makes-the-test-true ts-scm-eval-bitand m5d-vg-all ts-row-eval-of-integer
    endp car-cons cdr-cons (:e 4vec-bitand) (:e natp) (:e integerp) (:e car) (:e cdr) (:e consp) (:e integer-listp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scm-checked-ports
 (implies (and (booleanp high) (booleanp a))
   (equal (svex-eval (ts-scm-port high a t) env) (svex-eval (ts-scm-port high a nil) env)))
 :hints (("Goal" :cases (high a) :use (ts-scm-hi-a ts-scm-hi-b ts-scm-lo-a ts-scm-lo-b)
    :in-theory (union-theories '(booleanp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scm-factors
 (implies (and (booleanp high) (booleanp a) (ts-factor-clock-p 44 2 env) (unsigned-byte-p 40 (svex-eval (ts-ard-bus :score) env)))
   (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-scm-bits high a) env)))
 :hints (("Goal" :use (ts-scm-issue-enable ts-scm-checked-ports
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scm-enable)) (rhs (ts-factor-dsp high a t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scm-enable)) (rhs (ts-scm-bits high a))))
    :in-theory (union-theories '(ts-scm-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-scm-the-mapped-multipliers-capture-the-signed-score-and-its-fixed-coefficient
 (let* ((env (ts-qn-env p prior)) (word (svex-eval (ts-ard-bus :score) env)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 44 2 env) (unsigned-byte-p 40 word))
   (ts-factor-latched-p (logext 40 word) 11585 (ts-factor-rising-env p q prior))))
 :hints (("Goal" :use ((:instance ts-scm-sliced-high-keeps-its-sign (x (logext 40 (svex-eval (ts-ard-bus :score) (ts-qn-env p prior))))))
   :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock ts-scm-factors ts-scm-bits
      ts-scm-eval-slice ts-scm-numeric-sign ts-rng-width-on-an-integer ts-row-eval-of-integer acl2::unsigned-byte-p-forward
      (:t loghead) (:t logext) (:e logext) (:e loghead) (:e integerp) (:e booleanp) (:e natp) (:e posp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (fgl::def-fgl-thm ts-scm-extend (equal (logext 47 (logext 40 x)) (logext 40 x)) :rule-classes nil))
(defthmd ts-scm-the-mapped-product-register-receives-the-signed-score-times-11585
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (word (svex-eval (ts-ard-bus :score) env)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 44 2 env) (ts-factor-clock-p 44 3 next) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 40 word) 11585)))))
 :hints (("Goal" :use (ts-scm-the-mapped-multipliers-capture-the-signed-score-and-its-fixed-coefficient
   (:instance ts-scm-extend (x (svex-eval (ts-ard-bus :score) (ts-qn-env p prior))))
   (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product (pc 44) (env (ts-factor-rising-env p q prior))
               (x (logext 40 (svex-eval (ts-ard-bus :score) (ts-qn-env p prior)))) (y 11585)))
   :in-theory (union-theories '((:e integerp) (:t logext) (:e logext) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-scm-numeric-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(local (defthmd ts-scm-clocked-mac
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                  (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock
     (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scm-next-target
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rc-target kind age nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rc-target kind age t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-rc-target ts-rc-dest ts-norm-a ts-rad-a-physical-state-word-follows-one-clock
   ts-scm-clocked-mac (:e cons) (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-scm-count (n) (if (zp n) 0 (1+ (ts-scm-count (1- n))))))
(local (defthmd ts-scm-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-scm-count n) :in-theory (union-theories '((:induction ts-scm-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scm-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-scm-following-environment
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-scm-next-index-arithmetic) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-scm-clock-law (i proof name)
 `(local (defthmd ,name
   (implies (and (ts-ssm-window-p 8 44 pins prior)
                 (ts-rc-source-p :mul ,i (ts-mp-env-at ,i pins prior)))
    (equal (svex-eval (ts-rc-target :mul ,i nil) (ts-mp-env-at ,(1+ i) pins prior)) (ts-rc-value :mul ,i (ts-mp-env-at ,i pins prior))))
   :hints (("Goal" :use ((:instance ,proof (env (ts-mp-env-at ,i pins prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scm-retire-guard ,i)) (rhs (ts-rc-actual :mul ,i)) (env (ts-mp-env-at ,i pins prior)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-scm-retire-guard ,i)) (rhs (ts-rc-expected :mul ,i)) (env (ts-mp-env-at ,i pins prior)))
    (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pc 44) (pcs '(44)) (age ,i) (env (ts-mp-env-at ,i pins prior)))
    (:instance ts-scm-next-target (kind :mul) (age ,i) (p (nth ,i pins)) (q (nth ,(1+ i) pins)) (prior (ts-mp-state-at ,i pins prior)))
    (:instance ts-scm-following-environment (i ,i)) (:instance ts-scm-window-clock (pc 44) (n 8) (i ,i)))
    :in-theory (union-theories '(ts-rc-value ts-rc-target ts-rc-source-p ts-scm-retire-port ts-scm-retire-guard ts-rc-actual ts-rc-expected ts-rc-old
     ts-scm-numeric-add ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward
     ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
     ts-scm-eval-bitand m5d-vg-all ts-mp-env-at ts-qd-selected ts-row-eval-of-integer natp
      (:e ts-rc-dest) (:e natp) (:e posp) (:e integerp) (:e unsigned-byte-p) (:e 4vec-bitand) (:e integer-listp)
     (:e member-equal) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))))
(ts-scm-clock-law 2 ts-scm-retire-2 ts-scm-physical-clock-2)
(ts-scm-clock-law 3 ts-scm-retire-3 ts-scm-physical-clock-3)
(ts-scm-clock-law 4 ts-scm-retire-4 ts-scm-physical-clock-4)
(ts-scm-clock-law 5 ts-scm-retire-5 ts-scm-physical-clock-5)
(ts-scm-clock-law 6 ts-scm-retire-6 ts-scm-physical-clock-6)
(ts-scm-clock-law 7 ts-scm-retire-7 ts-scm-physical-clock-7)

(defun ts-scm-window-p (head col pins prior)
 (and (ts-ssm-window-p 8 44 pins prior)
      (ts-ard-read-p :score 44 head col 0 (nth 0 pins) (nth 1 pins) prior)
      (unsigned-byte-p 40 (ts-ard-word :score (logapp 7 col head) prior))))
(defun ts-scm-product (word) (loghead 64 (* (logext 40 word) 11585)))
(local (defthmd ts-scm-raised-product
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-norm-a "product" nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-norm-a "product" t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-norm-a ts-rad-a-physical-state-word-follows-one-clock
   (:e ts-head-weight-path-compatible-p) (:e natp) (:e cons)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-scm-read-then-issue
 (implies (ts-scm-window-p head col pins prior)
  (equal (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 4 pins prior))
         (ts-scm-product (ts-ard-word :score (logapp 7 col head) prior))))
 :hints (("Goal" :use ((:instance ts-ard-the-two-read-clocks-supply-the-original-query-score-probability-or-attention-word
    (site :score) (pc 44) (inner 0) (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
   (:instance ts-scm-the-mapped-product-register-receives-the-signed-score-times-11585
    (p (nth 2 pins)) (q (nth 3 pins)) (prior (ts-mp-state-at 2 pins prior)))
   (:instance ts-scm-raised-product (p (nth 3 pins)) (q (nth 4 pins)) (prior (ts-mp-state-at 3 pins prior)))
   (:instance ts-scm-window-clock (pc 44) (n 8) (i 2)) (:instance ts-scm-window-clock (pc 44) (n 8) (i 3)))
  :in-theory (union-theories '(ts-scm-window-p ts-scm-product ts-ard-index (:e ts-ard-grid-p) (:e ts-ard-bank)
     ts-mp-env-at ts-mp-state-at ts-factor-rising-env (:e binary-+) (:e zp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-scm-width (unsigned-byte-p 64 (loghead 64 x)) :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))
(local (defthmd ts-scm-is-word (unsigned-byte-p 64 (ts-scm-product word)) :hints (("Goal" :in-theory (enable ts-scm-product ts-scm-width)))))
(local (defthmd ts-scm-id (implies (unsigned-byte-p 64 x) (equal (loghead 64 (+ 0 x)) x)) :hints (("Goal" :in-theory (enable acl2::loghead-identity)))))
(defthmd ts-scm-the-score-scaling-multiply-writes-11585-times-the-original-signed-score-after-eight-clocks
 (let ((word (ts-ard-word :score (logapp 7 col head) prior)))
 (implies (ts-scm-window-p head col pins prior)
    (equal (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 8 pins prior)) (ts-scm-product word))))
 :hints (("Goal" :use (ts-scm-physical-clock-2 ts-scm-physical-clock-3 ts-scm-physical-clock-4 ts-scm-physical-clock-5
    ts-scm-physical-clock-6 ts-scm-physical-clock-7 ts-scm-read-then-issue (:instance ts-scm-is-word (word (ts-ard-word :score (logapp 7 col head) prior)))
    (:instance ts-scm-width (x (+ (svex-eval (ts-norm-a "accumulator" nil) (ts-mp-env-at 4 pins prior)) (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 4 pins prior))))))
   :in-theory (union-theories '(ts-scm-window-p ts-scm-id ts-rc-source-p ts-rc-value ts-rc-old ts-rc-dest ts-rc-target ts-row-eval-of-integer
     bitops::unsigned-byte-p-of-loghead (:e member-equal) (:e posp) (:e nfix) (:e integerp) (:e unsigned-byte-p) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
