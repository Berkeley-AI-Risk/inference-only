; Verify the actual issue and multiplication clocks for both final normalization factors.
(in-package "SV")
(include-book "fitted-normalization-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-product-math" :dir :fit14-slow :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Compare fitted expressions with replayable, ACL2-checked SAT certificates.

(defun ts-factor-certify-pair (lhs rhs lform rform name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
 (value `(defthmd ,name (equal (svex-eval ,lform env) (svex-eval ,rform env))
  :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
      (lhs ,lform) (rhs ,rform) (masks nil) (proof ',pf)))
   :in-theory (union-theories '((:e ,(car lform)) (:e ,(car rform)) (:e s14-public-bit-difference)
           (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))))
(defmacro ts-factor-compare (x y name)
 `(make-event (ts-factor-certify-pair ,x ,y ',x ',y ',name state)))

; At instruction 94 the factors are the signed X RAM output and W10 coefficient.
; Instruction 95 multiplies its captured scalar by the constant 512.

(defun ts-factor-x () (ts-launch-word 16 '("core" "x_mem_x_mem_0_0_s" . "bp_reg_sync") nil))
(defun ts-factor-dsp (high a next)
  (ts-launch-word (if a 27 36)
    (list* "core" (if high "mult_89393_0_s" "mult_89392_0_s") (if a "ina_reg_sync" "inb_reg_sync")) next))
(defun ts-factor-arg (pc a)
 (if a (if (equal pc 94) (svex-call 'signx (list 16 (ts-factor-x))) (ts-div-source :a))
       (if (equal pc 94) (svex-call 'signx (list 10 (ts-head-arithmetic-field :weight))) 512)))
(defun ts-factor-bits (high a pc)
 (let ((v (ts-factor-arg pc a)))
  (cond ((not a) (s14-public-limit-term 36 v))
        (high (s14-public-limit-term 27 (svex-call 'signx (list 21 (svex-call 'partsel (list 26 21 v))))))
        (t (s14-public-limit-term 26 v)))))
(defun ts-factor-guard (pc)
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :pc) pc)
   (m5d-vg-test '=== (ts-launch-observe :age) 2)
   (m5d-vg-test '=== (ts-launch-observe :busy) 1) (m5d-vg-test '=== (ts-launch-observe :fault) 0)
   (m5d-vg-test '=== (ts-control-cancel-form) 0)
   (if (equal pc 94) (ts-product-clock-guard-defined '(16 10) (list (ts-factor-x) (ts-head-arithmetic-field :weight)))
                     (ts-head-clock-sized 64 (ts-div-source :a))))))
(defun ts-factor-output (pc high a actual)
  (ts-qd-selected (ts-factor-guard pc) (if actual (ts-factor-dsp high a t) (ts-factor-bits high a pc))))
(ts-factor-compare (ts-factor-output 94 nil t t) (ts-factor-output 94 nil t nil) ts-factor-issue-94-lo-a)
(ts-factor-compare (ts-factor-output 94 nil nil t) (ts-factor-output 94 nil nil nil) ts-factor-issue-94-lo-b)
(ts-factor-compare (ts-factor-output 94 t t t) (ts-factor-output 94 t t nil) ts-factor-issue-94-hi-a)
(ts-factor-compare (ts-factor-output 94 t nil t) (ts-factor-output 94 t nil nil) ts-factor-issue-94-hi-b)
(ts-factor-compare (ts-factor-output 95 nil t t) (ts-factor-output 95 nil t nil) ts-factor-issue-95-lo-a)
(ts-factor-compare (ts-factor-output 95 nil nil t) (ts-factor-output 95 nil nil nil) ts-factor-issue-95-lo-b)
(ts-factor-compare (ts-factor-output 95 t t t) (ts-factor-output 95 t t nil) ts-factor-issue-95-hi-a)
(ts-factor-compare (ts-factor-output 95 t nil t) (ts-factor-output 95 t nil nil) ts-factor-issue-95-hi-b)

; Identify the two literal multiply nodes in the fitted product register's next-state logic.
; Replace them with arbitrary values for the fabric check, then reconnect the exact nodes.

(defun ts-factor-multiply-nodes (nodes)
 (if (endp nodes) nil
  (let ((x (car nodes))) (if (and (eq (svex-kind x) :call) (eq (svex-call->fn x) '*))
                             (cons x (ts-factor-multiply-nodes (cdr nodes))) (ts-factor-multiply-nodes (cdr nodes))))))

(defun ts-factor-input-name (which a)
 (list* "core" (if which "mult_89393_0_s" "mult_89392_0_s") (if a "ina_reg_sync" "inb_reg_sync")))
(defun ts-factor-all-products ()
 (remove-duplicates-equal (ts-factor-multiply-nodes (svex-subnodes (ts-norm-a "product" t)))))
(defun ts-factor-find-product (key nodes)
 (if (endp nodes) nil
    (if (member-equal key (svex-vars (car nodes))) (car nodes)
      (ts-factor-find-product key (cdr nodes)))))
(defun ts-factor-native-product (high)
 (ts-factor-find-product (s14-public-register-key (ts-factor-input-name high t)) (ts-factor-all-products)))
(defun ts-factor-macro-word (high) (if high "norm_higher_product" "norm_lower_product"))
(defun ts-factor-macro-var (high) (svex-var (ts-factor-macro-word high)))
(defun ts-factor-cut-products (tree cuts)
 (declare (xargs :guard (alistp cuts) :verify-guards t))
 (let ((hit (hons-get tree cuts)))
   (cond (hit (cdr hit))
         ((atom tree) tree)
         (t (hons (ts-factor-cut-products (car tree) cuts)
                  (ts-factor-cut-products (cdr tree) cuts))))))
(local (memoize 'ts-factor-cut-products :condition '(consp tree)))
(defun ts-factor-raw-product (actual)
 (if actual (ts-norm-a "product" t)
   (let ((cuts (list (cons (ts-factor-native-product nil) (ts-factor-macro-var nil))
                     (cons (ts-factor-native-product t) (ts-factor-macro-var t)))))
     (with-fast-alist cuts (ts-factor-cut-products (ts-norm-a "product" t) cuts)))))
(defun ts-factor-links ()
 (list (cons (ts-factor-macro-word nil) (ts-factor-native-product nil))
       (cons (ts-factor-macro-word t) (ts-factor-native-product t))))
(assert-event (and (eq (svex-kind (ts-factor-native-product nil)) :call)
                   (eq (svex-kind (ts-factor-native-product t)) :call)
                   (not (equal (ts-factor-native-product nil) (ts-factor-native-product t)))
                   (hons-equal (svex-compose (ts-factor-raw-product nil) (ts-factor-links)) (ts-factor-raw-product t))))
(defun ts-factor-cursor (pc age)
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :pc) pc)
   (m5d-vg-test '=== (ts-launch-observe :age) age) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
   (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0))))
(defun ts-factor-fabric-term (pc actual)
 (let* ((lo (s14-public-limit-term 63 (ts-factor-macro-var nil))) (hi (s14-public-limit-term 63 (ts-factor-macro-var t)))
        (guard (m5d-vg-all (list (ts-factor-cursor pc 3) (ts-product-clock-guard-defined '(63 63) (list lo hi))))))
  (ts-qd-selected guard
   (if actual (ts-factor-raw-product nil)
    (s14-public-limit-term 64 (svex-call '+ (list (svex-call 'signx (list 63 lo)) (svex-call 'concat (list 26 0 hi)))))))))
(ts-factor-compare (ts-factor-fabric-term 94 t) (ts-factor-fabric-term 94 nil) ts-factor-94-abstract-partial-products)
(ts-factor-compare (ts-factor-fabric-term 95 t) (ts-factor-fabric-term 95 nil) ts-factor-95-abstract-partial-products)

(defun ts-factor-part (high) (s14-public-limit-term 63 (ts-factor-native-product high)))

(defun ts-factor-combined-product ()
 (s14-public-limit-term 64 (svex-call '+ (list (svex-call 'signx (list 63 (ts-factor-part nil)))
                               (svex-call 'concat (list 26 0 (ts-factor-part t)))))))
(defun ts-factor-part-guard (pc)
 (m5d-vg-all (list (ts-factor-cursor pc 3) (ts-product-clock-guard-defined '(63 63) (list (ts-factor-part nil) (ts-factor-part t))))))
(defmacro ts-factor-reconnect (pc lemma name)
 `(defthmd ,name
  (implies (equal (svex-eval (ts-factor-part-guard ,pc) env) 1)
   (equal (svex-eval (ts-norm-a "product" t) env) (svex-eval (ts-factor-combined-product) env)))
  :hints (("Goal" :use ((:instance ,lemma (env (append (svex-alist-eval (ts-factor-links) env) env)))
    (:instance svex-eval-of-svex-compose (x (ts-factor-fabric-term ,pc t)) (a (ts-factor-links)))
    (:instance svex-eval-of-svex-compose (x (ts-factor-fabric-term ,pc nil)) (a (ts-factor-links)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-factor-part-guard ,pc)) (rhs (ts-norm-a "product" t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-factor-part-guard ,pc)) (rhs (ts-factor-combined-product))))
   :in-theory (union-theories '((:e ts-factor-fabric-term) (:e ts-factor-links) (:e svex-compose)
              (:e ts-factor-part-guard) (:e ts-factor-combined-product) (:e ts-norm-a) (:e svex-call) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(ts-factor-reconnect 94 ts-factor-94-abstract-partial-products ts-factor-first-physical-product-uses-both-dsp-outputs)
(ts-factor-reconnect 95 ts-factor-95-abstract-partial-products ts-factor-second-physical-product-uses-both-dsp-outputs)

; Prove the integer meaning of each actual multiplier input and of its result.

(defun ts-factor-argument-form (high a actual)
 (if actual (nth (if a 0 1) (svex-call->args (ts-factor-native-product high)))
    (s14-public-limit-term 63 (svex-call 'signx (list (if a 27 36) (ts-factor-dsp high a nil))))))
(ts-factor-compare (ts-factor-argument-form nil nil t) (ts-factor-argument-form nil nil nil) ts-factor-lower-b-forms-the-signed-product-argument)
(ts-factor-compare (ts-factor-argument-form nil t t) (ts-factor-argument-form nil t nil) ts-factor-lower-a-forms-the-signed-product-argument)
(ts-factor-compare (ts-factor-argument-form t nil t) (ts-factor-argument-form t nil nil) ts-factor-upper-b-forms-the-signed-product-argument)
(ts-factor-compare (ts-factor-argument-form t t t) (ts-factor-argument-form t t nil) ts-factor-upper-a-forms-the-signed-product-argument)
(local (defthmd ts-factor-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-factor-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-factor-numeric-multiply
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '* (list x y)) env) (* (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-times 4vec-p-when-integerp)))))

(local (defthmd ts-factor-expected-argument-value
 (implies (integerp (svex-eval (ts-factor-dsp high a nil) env))
    (equal (svex-eval (ts-factor-argument-form high a nil) env) (loghead 63 (logext (if a 27 36) (svex-eval (ts-factor-dsp high a nil) env)))))
 :hints (("Goal" :cases (a) :in-theory (union-theories '(ts-factor-argument-form ts-factor-numeric-limit ts-factor-numeric-sign
     (:t logext) (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-factor-operand-shapes
 (implies (and (booleanp high) (booleanp a) (integerp (svex-eval (ts-factor-dsp high a nil) env)))
    (equal (svex-eval (ts-factor-argument-form high a t) env) (loghead 63 (logext (if a 27 36) (svex-eval (ts-factor-dsp high a nil) env)))))
 :hints (("Goal" :cases ((eq high t) (eq a t))
   :in-theory (union-theories '(booleanp ts-factor-upper-a-forms-the-signed-product-argument ts-factor-upper-b-forms-the-signed-product-argument
        ts-factor-lower-a-forms-the-signed-product-argument ts-factor-lower-b-forms-the-signed-product-argument
        ts-factor-expected-argument-value (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthm ts-factor-two-arguments-are-the-physical-multiply
 (implies (booleanp high)
  (equal (ts-factor-native-product high) (svex-call '* (list (ts-factor-argument-form high t t) (ts-factor-argument-form high nil t)))))
 :hints (("Goal" :cases ((eq high t)) :in-theory (union-theories '(booleanp (:e ts-factor-native-product) (:e ts-factor-argument-form) (:e svex-call) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(local (defthmd ts-factor-node-numerical
 (implies (and (booleanp high) (integerp (svex-eval (ts-factor-argument-form high t t) env))
                    (integerp (svex-eval (ts-factor-argument-form high nil t) env)))
    (equal (svex-eval (ts-factor-native-product high) env)
           (* (svex-eval (ts-factor-argument-form high t t) env) (svex-eval (ts-factor-argument-form high nil t) env))))
 :hints (("Goal" :use (ts-factor-two-arguments-are-the-physical-multiply
            (:instance ts-factor-numeric-multiply (x (ts-factor-argument-form high t t)) (y (ts-factor-argument-form high nil t))))
      :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-factor-each-physical-dsp-produces-the-signed-product
 (let ((a (svex-eval (ts-factor-dsp high t nil) env)) (b (svex-eval (ts-factor-dsp high nil nil) env)))
  (implies (and (booleanp high) (integerp a) (integerp b))
      (equal (svex-eval (ts-factor-part high) env) (loghead 63 (* (logext 27 a) (logext 36 b))))))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-part ts-factor-numeric-limit ts-factor-node-numerical ts-factor-operand-shapes
      bitops::loghead-of-*-of-loghead-same ifix (:t loghead) (:t logext) (:e booleanp) (:e natp) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))

; Combine the physical partial products using the signed 47-by-33 arithmetic identity.

(defun ts-factor-latched-p (x y env)
 (and (equal (svex-eval (ts-factor-dsp nil t nil) env) (loghead 26 x))
      (equal (svex-eval (ts-factor-dsp t t nil) env) (loghead 27 (logext 21 (logtail 26 x))))
      (equal (svex-eval (ts-factor-dsp nil nil nil) env) (loghead 36 (logext 33 y)))
      (equal (svex-eval (ts-factor-dsp t nil nil) env) (loghead 36 (logext 33 y)))))
(local (defthmd ts-factor-canonical-limbs
 (implies (and (integerp x) (integerp y) (ts-factor-latched-p x y env))
     (and (equal (svex-eval (ts-factor-part nil) env) (s14-routed-low-dout x y))
          (equal (svex-eval (ts-factor-part t) env) (s14-routed-high-dout x y))))
 :hints (("Goal" :use ((:instance ts-factor-each-physical-dsp-produces-the-signed-product (high nil))
         (:instance ts-factor-each-physical-dsp-produces-the-signed-product (high t))
         (:instance s14-literal-general-dsp-produces-the-signed27-by-signed36-product (a (loghead 26 x)) (b (loghead 36 (logext 33 y))))
         (:instance s14-literal-general-dsp-produces-the-signed27-by-signed36-product (a (loghead 27 (logext 21 (logtail 26 x)))) (b (loghead 36 (logext 33 y)))))
  :in-theory (union-theories '(ts-factor-latched-p s14-routed-low-dout s14-routed-high-dout (:t loghead) (:e booleanp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-factor-physical-limb-size
 (implies (and (booleanp high) (integerp (svex-eval (ts-factor-dsp high t nil) env))
                  (integerp (svex-eval (ts-factor-dsp high nil nil) env)))
   (unsigned-byte-p 63 (svex-eval (ts-factor-part high) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-each-physical-dsp-produces-the-signed-product bitops::unsigned-byte-p-of-loghead
    (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-factor-numeric-shift
 (implies (integerp (svex-eval form env)) (equal (svex-eval (svex-call 'concat (list 26 0 form)) env) (ash (svex-eval form env) 26)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-concat bitops::logapp-of-i-0)))))
(local (defthmd ts-factor-numeric-add
 (implies (and (integerp (svex-eval x env)) (integerp (svex-eval y env))) (equal (svex-eval (svex-call '+ (list x y)) env) (+ (svex-eval x env) (svex-eval y env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(local (defthmd ts-factor-routed-sum
 (let ((lo (svex-eval (ts-factor-part nil) env)) (hi (svex-eval (ts-factor-part t) env)))
 (implies (and (integerp lo) (integerp hi)) (equal (svex-eval (ts-factor-combined-product) env) (loghead 64 (+ (logext 63 lo) (ash hi 26))))))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-combined-product ts-factor-numeric-limit ts-factor-numeric-add ts-factor-numeric-sign
          ts-factor-numeric-shift (:t logext) (:t ash) (:e natp) (:e posp) (:e equal)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-factor-the-fitted-paired-multipliers-reassemble-the-exact-signed-product
 (implies (and (integerp x) (integerp y) (ts-factor-latched-p x y env))
     (equal (svex-eval (ts-factor-combined-product) env) (loghead 64 (* (logext 47 x) (logext 33 y)))))
 :hints (("Goal" :use (ts-factor-canonical-limbs ts-factor-routed-sum
         (:instance s14-literal-general-dsp-pair-and-shift-produce-the-signed47-by-signed33-low-word (a x) (b y))
         (:instance ts-factor-physical-limb-size (high nil)) (:instance ts-factor-physical-limb-size (high t)))
   :in-theory (union-theories '(ts-factor-latched-p unsigned-byte-p integer-range-p (:t loghead) (:e booleanp) (:e equal))
                               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Propagate the vendor register values through an actual fitted clock.

(local (defthmd ts-factor-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-factor-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))
(local (defthmd ts-factor-one-literal-input-capture
 (implies (and (member-equal pc '(94 95)) (booleanp high) (booleanp a) (equal (svex-eval (ts-factor-guard pc) env) 1))
    (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-factor-bits high a pc) env)))
 :hints (("Goal" :cases ((equal pc 94) (equal high t) (equal a t))
   :use ((:instance ts-probability-true-guard-selects-the-expression (en (ts-factor-guard pc)) (rhs (ts-factor-dsp high a t)))
         (:instance ts-probability-true-guard-selects-the-expression (en (ts-factor-guard pc)) (rhs (ts-factor-bits high a pc)))
         ts-factor-issue-94-lo-a ts-factor-issue-94-lo-b ts-factor-issue-94-hi-a ts-factor-issue-94-hi-b
         ts-factor-issue-95-lo-a ts-factor-issue-95-lo-b ts-factor-issue-95-hi-a ts-factor-issue-95-hi-b)
  :in-theory (union-theories '(ts-factor-output ts-qd-selected booleanp member-equal (:e consp) (:e car) (:e cdr) (:e endp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defun ts-factor-rising-env (p q prior) (ts-qn-env q (ts-row-state-after prior p)))
(defthmd ts-factor-four-dsp-input-registers-follow-the-fitted-clock
 (implies (and (booleanp high) (booleanp a) (ts-qn-bits-p p))
  (equal (svex-eval (ts-factor-dsp high a nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-factor-dsp high a t) (ts-qn-env p prior))))
 :hints (("Goal" :cases ((equal high t) (equal a t)) :use ((:instance ts-row-state-form-denotes-actual-observed-clock
          (name (ts-factor-input-name high a)) (rst (car p)) (rx (cadr p))))
    :in-theory (union-theories '(ts-factor-rising-env ts-factor-dsp ts-factor-input-name ts-qn-env ts-qn-bits-p
         ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
         ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
         svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
         (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp) booleanp
         (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-factor-issuing-the-two-operands-fills-both-multipliers-on-the-next-clock
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-factor-arg pc t) env)) (y (svex-eval (ts-factor-arg pc nil) env)))
 (implies (and (member-equal pc '(94 95)) (ts-qn-bits-p p) (equal (svex-eval (ts-factor-guard pc) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next)))
 :hints (("Goal" :use ((:instance ts-factor-sliced-high-keeps-its-sign (x (svex-eval (ts-factor-arg pc t) (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock
         ts-factor-one-literal-input-capture ts-factor-bits ts-factor-numeric-limit ts-factor-numeric-sign ts-factor-eval-slice
         acl2::logext-identity signed-byte-p integer-range-p (:t loghead) (:t logext) (:e booleanp) (:e posp) (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Conclude from the issued values and cursor on consecutive clocks.

(defun ts-factor-clock-p (pc age env)
 (and (equal (svex-eval (ts-launch-observe :pc) env) pc) (equal (svex-eval (ts-launch-observe :age) env) age)
      (equal (svex-eval (ts-launch-observe :busy) env) 1) (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0)))
(defun ts-factor-data-p (pc env)
 (if (equal pc 94) (and (unsigned-byte-p 16 (svex-eval (ts-factor-x) env))
                        (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) env)))
                   (unsigned-byte-p 64 (svex-eval (ts-div-source :a) env))))
(defun ts-factor-x-value (pc env)
 (if (equal pc 94) (logext 16 (svex-eval (ts-factor-x) env)) (svex-eval (ts-div-source :a) env)))
(defun ts-factor-y-value (pc env)
 (if (equal pc 94) (logext 10 (svex-eval (ts-head-arithmetic-field :weight) env)) 512))
(local (defthmd ts-factor-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-factor-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-factor-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-factor-known-equality m5d-vg-all ts-factor-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-factor-known-issue-enables-the-fitted-multipliers
 (implies (and (member-equal pc '(94 95)) (ts-factor-data-p pc env) (ts-factor-clock-p pc 2 env))
   (equal (svex-eval (ts-factor-guard pc) env) 1))
 :hints (("Goal" :cases ((eq pc 94)) :in-theory (union-theories '(ts-factor-guard ts-factor-data-p ts-factor-clock-p ts-factor-known-equality
    ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
    m5d-vg-all ts-factor-eval-bitand ts-row-eval-of-integer member-equal (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-factor-a-captured-pair-enables-the-fitted-product
 (implies (and (natp pc) (ts-factor-clock-p pc 3 env) (ts-factor-latched-p x y env))
     (equal (svex-eval (ts-factor-part-guard pc) env) 1))
 :hints (("Goal" :use ((:instance ts-factor-physical-limb-size (high t)) (:instance ts-factor-physical-limb-size (high nil)))
  :in-theory (union-theories '(ts-factor-part-guard ts-factor-cursor-value ts-factor-latched-p ts-product-clock-defined-operands-make-the-guard-true
    ts-product-clock-defined-operands-p m5d-vg-all ts-factor-eval-bitand ts-row-eval-of-integer (:t loghead) (:e booleanp) (:e natp) (:e integerp) (:e 4vec-bitand)
    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-factor-weight-extends-to-the-general-port
 (and (signed-byte-p 33 (logext 10 w)) (equal (logext 33 (logext 10 w)) (logext 10 w)) (equal (logext 47 (logext 16 x)) (logext 16 x))) :rule-classes nil))
(local (defthmd ts-factor-input-values-at-issue
 (implies (ts-factor-data-p pc env)
   (and (equal (svex-eval (ts-factor-arg pc t) env) (ts-factor-x-value pc env))
        (equal (svex-eval (ts-factor-arg pc nil) env) (ts-factor-y-value pc env))
        (integerp (ts-factor-x-value pc env)) (integerp (ts-factor-y-value pc env)) (signed-byte-p 33 (ts-factor-y-value pc env))))
 :hints (("Goal" :cases ((equal pc 94)) :use ((:instance ts-factor-weight-extends-to-the-general-port
    (w (svex-eval (ts-head-arithmetic-field :weight) env)) (x (svex-eval (ts-factor-x) env))))
   :in-theory (union-theories '(ts-factor-data-p ts-factor-arg ts-factor-x-value ts-factor-y-value ts-factor-numeric-sign ts-row-eval-of-integer unsigned-byte-p
        integer-range-p (:t logext) (:e signed-byte-p) (:e integerp) (:e posp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-factor-two-physical-clocks-capture-and-multiply-the-issued-factors
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
   (implies (and (member-equal pc '(94 95)) (ts-qn-bits-p p) (ts-factor-data-p pc env)
                 (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next))
      (equal (svex-eval (ts-norm-a "product" t) next)
             (loghead 64 (* (logext 47 (ts-factor-x-value pc env)) (logext 33 (ts-factor-y-value pc env)))))))
 :hints (("Goal" :cases ((eq pc 94)) :use (
       (:instance ts-factor-input-values-at-issue (env (ts-qn-env p prior)))
       (:instance ts-factor-known-issue-enables-the-fitted-multipliers (env (ts-qn-env p prior)))
       ts-factor-issuing-the-two-operands-fills-both-multipliers-on-the-next-clock
       (:instance ts-factor-a-captured-pair-enables-the-fitted-product (env (ts-factor-rising-env p q prior))
               (x (ts-factor-x-value pc (ts-qn-env p prior))) (y (ts-factor-y-value pc (ts-qn-env p prior))))
       (:instance ts-factor-first-physical-product-uses-both-dsp-outputs (env (ts-factor-rising-env p q prior)))
       (:instance ts-factor-second-physical-product-uses-both-dsp-outputs (env (ts-factor-rising-env p q prior)))
       (:instance ts-factor-the-fitted-paired-multipliers-reassemble-the-exact-signed-product
              (env (ts-factor-rising-env p q prior)) (x (ts-factor-x-value pc (ts-qn-env p prior))) (y (ts-factor-y-value pc (ts-qn-env p prior)))))
    :in-theory (union-theories '(member-equal (:e natp) (:e consp) (:e cdr) (:e car) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
