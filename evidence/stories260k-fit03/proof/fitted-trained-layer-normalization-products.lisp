; Trace the layer normalization gains and scaling operands through both fitted DSPs to their physical product.
(in-package "SV")
(include-book "fitted-serial-sample-token-and-successor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midnorm-sites (gain) (if gain '(6 63 94) '(7 64 95)))
(defun ts-midnorm-guard (gain)
 (m5d-vg-all (list (ts-gm-clock (ts-midnorm-sites gain) 2)
    (ts-head-clock-sized 48 (ts-rms-ss t nil))
    (if gain (ts-product-clock-guard-defined '(16 10) (list (ts-factor-x) (ts-head-arithmetic-field :weight)))
             (ts-head-clock-sized 64 (ts-div-source :a))))))
(defun ts-midnorm-port (gain high a actual)
 (ts-qd-selected (ts-midnorm-guard gain)
    (if actual (ts-factor-dsp high a t) (ts-factor-bits high a (if gain 94 95)))))
(defmacro ts-midnorm-check (gain high a name)
 `(ts-factor-compare (ts-midnorm-port ,gain ,high ,a t) (ts-midnorm-port ,gain ,high ,a nil) ,name))
(ts-midnorm-check t t t ts-midnorm-gain-high-a)
(ts-midnorm-check t t nil ts-midnorm-gain-high-b)
(ts-midnorm-check t nil t ts-midnorm-gain-low-a)
(ts-midnorm-check t nil nil ts-midnorm-gain-low-b)
(ts-midnorm-check nil t t ts-midnorm-scale-high-a)
(ts-midnorm-check nil t nil ts-midnorm-scale-high-b)
(ts-midnorm-check nil nil t ts-midnorm-scale-low-a)
(ts-midnorm-check nil nil nil ts-midnorm-scale-low-b)

(local (defthmd ts-midnorm-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-midnorm-numeric-limit
 (implies (and (natp width) (integerp (svex-eval form env))) (equal (svex-eval (s14-public-limit-term width form) env) (loghead width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat)))))
(local (defthmd ts-midnorm-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env))) (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-midnorm-eval-slice
 (implies (and (integerp (svex-eval form env)) (natp start) (natp n))
     (equal (svex-eval (svex-call 'partsel (list start n form)) env) (loghead n (logtail start (svex-eval form env)))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))
(local (fgl::def-fgl-thm ts-midnorm-sliced-high-keeps-its-sign
 (implies (integerp x) (equal (logext 21 (loghead 21 (logtail 26 x))) (logext 21 (logtail 26 x)))) :rule-classes nil))


(local (defthmd ts-midnorm-input-capture
 (implies (and (booleanp gain) (booleanp high) (booleanp a) (equal (svex-eval (ts-midnorm-guard gain) env) 1))
    (equal (svex-eval (ts-factor-dsp high a t) env) (svex-eval (ts-factor-bits high a (if gain 94 95)) env)))
 :hints (("Goal" :cases ((equal gain t) (equal high t) (equal a t))
  :use ((:instance ts-probability-true-guard-selects-the-expression (en (ts-midnorm-guard gain)) (rhs (ts-factor-dsp high a t)))
        (:instance ts-probability-true-guard-selects-the-expression (en (ts-midnorm-guard gain)) (rhs (ts-factor-bits high a (if gain 94 95))))
       ts-midnorm-gain-high-a ts-midnorm-gain-high-b ts-midnorm-gain-low-a ts-midnorm-gain-low-b
       ts-midnorm-scale-high-a ts-midnorm-scale-high-b ts-midnorm-scale-low-a ts-midnorm-scale-low-b)
  :in-theory (union-theories '(ts-midnorm-port ts-qd-selected booleanp (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midnorm-all-four-input-registers-capture-the-activation-and-trained-gain-or-the-scaling-operands
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior))
        (x (svex-eval (ts-factor-arg (if gain 94 95) t) env)) (y (svex-eval (ts-factor-arg (if gain 94 95) nil) env)))
 (implies (and (booleanp gain) (ts-qn-bits-p p) (equal (svex-eval (ts-midnorm-guard gain) env) 1)
               (integerp x) (signed-byte-p 33 y))
        (ts-factor-latched-p x y next)))
 :hints (("Goal" :use ((:instance ts-midnorm-input-capture (high nil) (a nil) (env (ts-qn-env p prior)))
      (:instance ts-midnorm-input-capture (high nil) (a t) (env (ts-qn-env p prior)))
      (:instance ts-midnorm-input-capture (high t) (a nil) (env (ts-qn-env p prior)))
      (:instance ts-midnorm-input-capture (high t) (a t) (env (ts-qn-env p prior)))
      (:instance ts-midnorm-sliced-high-keeps-its-sign (x (svex-eval (ts-factor-arg (if gain 94 95) t) (ts-qn-env p prior)))))
    :in-theory (union-theories '(ts-factor-latched-p ts-factor-four-dsp-input-registers-follow-the-fitted-clock
         ts-midnorm-input-capture ts-factor-bits ts-midnorm-numeric-limit ts-midnorm-numeric-sign ts-midnorm-eval-slice
         acl2::logext-identity signed-byte-p integer-range-p (:t loghead) (:t logext) (:e booleanp) (:e posp) (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midnorm-known-issue-enables-the-fitted-multipliers
 (implies (and (booleanp gain) (member-equal pc (ts-midnorm-sites gain)) (ts-factor-clock-p pc 2 env)
       (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)) (ts-factor-data-p (if gain 94 95) env))
   (equal (svex-eval (ts-midnorm-guard gain) env) 1))
 :hints (("Goal" :cases ((equal gain t)) :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-midnorm-sites gain)) (age 2)))
   :in-theory (union-theories '(ts-midnorm-guard ts-midnorm-sites ts-factor-data-p booleanp
    ts-product-clock-defined-size-makes-the-test-true ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
    m5d-vg-all ts-midnorm-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-midnorm-the-trained-gain-fits-the-general-port
 (and (signed-byte-p 33 (logext 10 w)) (equal (logext 33 (logext 10 w)) (logext 10 w)) (equal (logext 47 (logext 16 x)) (logext 16 x)))
 :rule-classes nil))
(local (defthmd ts-midnorm-input-values-at-issue
 (implies (ts-factor-data-p pc env)
   (and (equal (svex-eval (ts-factor-arg pc t) env) (ts-factor-x-value pc env))
        (equal (svex-eval (ts-factor-arg pc nil) env) (ts-factor-y-value pc env))
        (integerp (ts-factor-x-value pc env)) (integerp (ts-factor-y-value pc env)) (signed-byte-p 33 (ts-factor-y-value pc env))))
 :hints (("Goal" :cases ((equal pc 94)) :use ((:instance ts-midnorm-the-trained-gain-fits-the-general-port
    (w (svex-eval (ts-head-arithmetic-field :weight) env)) (x (svex-eval (ts-factor-x) env))))
   :in-theory (union-theories '(ts-factor-data-p ts-factor-arg ts-factor-x-value ts-factor-y-value ts-midnorm-numeric-sign ts-row-eval-of-integer unsigned-byte-p
        integer-range-p (:t logext) (:e signed-byte-p) (:e integerp) (:e posp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midnorm-sites-are-general-multipliers
 (implies (member-equal pc (ts-midnorm-sites gain)) (member-equal pc *ts-gm-program-counters*))
 :hints (("Goal" :in-theory (enable ts-midnorm-sites member-equal)))))
(defthmd ts-midnorm-two-executed-clocks-compute-the-gain-or-scale-product-at-each-normalization
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)) (template (if gain 94 95)))
  (implies (and (booleanp gain) (member-equal pc (ts-midnorm-sites gain)) (ts-qn-bits-p p)
       (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next) (ts-factor-data-p template env)
       (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next)
        (loghead 64 (* (logext 47 (ts-factor-x-value template env)) (logext 33 (ts-factor-y-value template env)))))))
 :hints (("Goal" :use (ts-midnorm-all-four-input-registers-capture-the-activation-and-trained-gain-or-the-scaling-operands
     (:instance ts-midnorm-input-values-at-issue (pc (if gain 94 95)) (env (ts-qn-env p prior)))
     (:instance ts-midnorm-known-issue-enables-the-fitted-multipliers (env (ts-qn-env p prior)))
     ts-midnorm-sites-are-general-multipliers
     (:instance ts-gm-all-twenty-six-instructions-write-the-exact-signed-product (env (ts-factor-rising-env p q prior))
         (x (ts-factor-x-value (if gain 94 95) (ts-qn-env p prior))) (y (ts-factor-y-value (if gain 94 95) (ts-qn-env p prior)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-midnorm-a-trained-layer-gain-and-the-signed-activation-produce-the-physical-product
 (let* ((start (ts-row-state-after (ts-row-state-after prior read) hold))
        (env (ts-qn-env issue start)) (next (ts-factor-rising-env issue multiply start))
        (x (svex-eval (ts-factor-x) env))
        (gain (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (member-equal pc '(6 63)) (ts-layer-gain-fetch-p pc ell row read hold prior) (ts-qn-bits-p issue)
     (ts-factor-clock-p pc 2 env) (ts-factor-clock-p pc 3 next)
     (unsigned-byte-p 16 x) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
    (equal (svex-eval (ts-norm-a "product" t) next) (loghead 64 (* (logext 16 x) gain)))))
 :hints (("Goal" :use ((:instance ts-layer-gain-two-fitted-clocks-deliver-the-trained-attention-or-feed-forward-normalization-coefficient (q issue))
    (:instance ts-midnorm-two-executed-clocks-compute-the-gain-or-scale-product-at-each-normalization (gain t)
       (p issue) (q multiply) (prior (ts-row-state-after (ts-row-state-after prior read) hold)))
    (:instance ts-midnorm-the-trained-gain-fits-the-general-port
       (w (svex-eval (ts-head-arithmetic-field :weight) (ts-qn-env issue (ts-row-state-after (ts-row-state-after prior read) hold))))
       (x (svex-eval (ts-factor-x) (ts-qn-env issue (ts-row-state-after (ts-row-state-after prior read) hold))))))
   :in-theory (union-theories '(ts-factor-rising-env ts-factor-x-value ts-factor-y-value ts-factor-data-p ts-midnorm-sites
        booleanp member-equal car-cons cdr-cons (:e booleanp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
