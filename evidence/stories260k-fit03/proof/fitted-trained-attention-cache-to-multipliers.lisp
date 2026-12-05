; Connect the physical selector and packed key/value memory outputs to both attention multipliers.
(in-package "SV")
(include-book "fitted-trained-attention-cache-read-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-kbus-path (v) (cons "core" (if v "vc_selected" "kc_selected")))
(defun ts-kbus-select (v next) (ts-launch-word 1 (ts-kbus-path v) next))
(defun ts-kbus-bank-term () (m5d-vg-test '=== (m5d-vg-test '< (ts-launch-observe :layer) 4) 0))
(defun ts-kbus-port (v age actual)
 (ts-qd-selected (ts-krd-guard v age) (if actual (ts-kbus-select v t) (if (equal age 0) (ts-kbus-bank-term) (ts-kbus-select v nil)))))
(ts-factor-compare (ts-kbus-port nil 0 t) (ts-kbus-port nil 0 nil) ts-kbus-key-select-0)
(ts-factor-compare (ts-kbus-port nil 1 t) (ts-kbus-port nil 1 nil) ts-kbus-key-select-1)
(ts-factor-compare (ts-kbus-port t 0 t) (ts-kbus-port t 0 nil) ts-kbus-value-select-0)
(ts-factor-compare (ts-kbus-port t 1 t) (ts-kbus-port t 1 nil) ts-kbus-value-select-1)

(defun ts-kbus-word-form (v b n)
 (if (zp n) 0 (svex-call 'concat (list (1- n) (ts-kbus-word-form v b (1- n))
        (svex-call 'partsel (list 0 1 (ts-krd-q v b (1- n) nil)))))))
(defun ts-kbus-mux (v)
 (svex-call '?* (list (ts-kbus-select v nil) (ts-kbus-word-form v 1 16) (ts-kbus-word-form v 0 16))))
(defun ts-kbus-factor-b (v)
 (s14-public-limit-term 36 (svex-call 'signx (list 16 (ts-kbus-mux v)))))
(defun ts-kbus-dsp-port (v high actual)
 (ts-qd-selected (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) 2) (ts-head-clock-sized 16 (ts-kbus-mux v))
       (ts-head-clock-sized 1 (ts-kbus-select v nil))))
    (if actual (ts-factor-dsp high nil t) (ts-kbus-factor-b v))))
(ts-factor-compare (ts-kbus-dsp-port nil nil t) (ts-kbus-dsp-port nil nil nil) ts-kbus-key-dsp-low)
(ts-factor-compare (ts-kbus-dsp-port nil t t) (ts-kbus-dsp-port nil t nil) ts-kbus-key-dsp-high)
(ts-factor-compare (ts-kbus-dsp-port t nil t) (ts-kbus-dsp-port t nil nil) ts-kbus-value-dsp-low)
(ts-factor-compare (ts-kbus-dsp-port t t t) (ts-kbus-dsp-port t t nil) ts-kbus-value-dsp-high)

(local (defthmd ts-kbus-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-kbus-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-kbus-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-kbus-known-equality m5d-vg-all ts-kbus-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kbus-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-kbus-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-guard-on
 (implies (ts-krd-clock-p v age head col inner ell env) (equal (svex-eval (ts-krd-guard v age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-krd-clock-p ts-krd-pc ts-krd-guard ts-kbus-cursor-value ts-kbus-less-than
    ts-product-clock-defined-size-makes-the-test-true ts-kbus-eval-bitand m5d-vg-all ts-row-eval-of-integer acl2::unsigned-byte-p-forward bitp
    endp car-cons cdr-cons (:e integerp) (:e natp) (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kbus-select-checks
 (implies (and (booleanp v) (bitp age)) (equal (svex-eval (ts-kbus-port v age t) env) (svex-eval (ts-kbus-port v age nil) env)))
 :hints (("Goal" :use (ts-kbus-key-select-0 ts-kbus-value-select-0 ts-kbus-key-select-1 ts-kbus-value-select-1)
    :cases (v (equal age 0)) :in-theory (union-theories '(booleanp bitp (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-select-value
 (implies (ts-krd-clock-p v age head col inner ell env)
  (equal (svex-eval (ts-kbus-select v t) env) (if (equal age 0) (ts-krd-bank ell) (svex-eval (ts-kbus-select v nil) env))))
 :hints (("Goal" :use (ts-kbus-select-checks ts-kbus-guard-on)
   :in-theory (union-theories '(ts-kbus-port ts-kbus-bank-term ts-kbus-select-true ts-kbus-known-equality ts-kbus-less-than
     ts-krd-clock-p ts-krd-bank ts-row-eval-of-integer acl2::unsigned-byte-p-forward (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kbus-selector-follows
 (implies (and (booleanp v) (ts-qn-bits-p p))
  (equal (svex-eval (ts-kbus-select v nil) (ts-factor-rising-env p q prior))
   (svex-eval (ts-kbus-select v t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 1) (path (ts-kbus-path v))))
  :cases (v) :in-theory (union-theories '(booleanp ts-kbus-select ts-kbus-path (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-kbus-read-p (v head col inner ell r h prior)
 (and (ts-qn-bits-p r) (ts-qn-bits-p h) (booleanp v)
      (ts-krd-clock-p v 0 head col inner ell (ts-qn-env r prior))
      (ts-krd-clock-p v 1 head col inner ell (ts-factor-rising-env r h prior))))
(defthmd ts-kbus-the-second-cache-read-clock-retains-the-fetched-bank-selector
 (implies (ts-kbus-read-p v head col inner ell r h prior)
  (equal (svex-eval (ts-kbus-select v nil) (ts-factor-rising-env h issue (ts-row-state-after prior r))) (ts-krd-bank ell)))
 :hints (("Goal" :use ((:instance ts-kbus-select-value (age 0) (env (ts-qn-env r prior)))
     (:instance ts-kbus-select-value (age 1) (env (ts-factor-rising-env r h prior)))
     (:instance ts-kbus-selector-follows (p r) (q h)) (:instance ts-kbus-selector-follows (p h) (q issue) (prior (ts-row-state-after prior r))))
   :in-theory (union-theories '(ts-kbus-read-p ts-factor-rising-env (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kbus-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-kbus-names-ok (v b reg n)
 (if (zp n) t (and (ts-head-weight-path-compatible-p (ts-kcell-path v b (1- n) reg)) (ts-kbus-names-ok v b reg (1- n))))))
(local (defthmd ts-kbus-name-below
 (implies (and (natp p) (natp n) (< p n) (ts-kbus-names-ok v b reg n))
   (ts-head-weight-path-compatible-p (ts-kcell-path v b p reg)))
 :hints (("Goal" :induct (ts-kbus-names-ok v b reg n) :in-theory (e/d (ts-kbus-names-ok) (ts-kcell-path ts-head-weight-path-compatible-p))))))
(local (defthmd ts-kbus-path-compatible
 (implies (and (member-equal reg '("ram_MEM" "bp_reg_sync")) (booleanp v) (bitp b) (natp p) (< p 16)) (ts-head-weight-path-compatible-p (ts-kcell-path v b p reg)))
 :hints (("Goal" :use ((:instance ts-kbus-name-below (n 16))) :cases ((equal reg "ram_MEM") (equal v t) (equal b 0))
       :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) booleanp bitp (:e natp) (:e ts-kbus-names-ok) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kbus-before
 (implies (and (booleanp v) (bitp b) (natp p) (< p 16))
  (and (equal (4vec-part-select 0 1 (svex-eval (ts-krd-q v b p nil) (ts-qn-env pin prior))) (ts-krd-bit v b p prior))
       (equal (svex-eval (ts-kcell-ram v b p nil) (ts-qn-env pin prior)) (ts-kcell-word v b p prior))))
 :hints (("Goal" :use ((:instance ts-kbus-path-compatible (reg "ram_MEM")) (:instance ts-kbus-path-compatible (reg "bp_reg_sync"))
     (:instance ts-kbus-old-register-lookup (p pin) (path (ts-kcell-path v b p "ram_MEM")))
     (:instance ts-kbus-old-register-lookup (p pin) (path (ts-kcell-path v b p "bp_reg_sync"))))
   :in-theory (union-theories '(ts-krd-q ts-krd-bit ts-kcell-ram ts-kcell-word (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-kbus-source (v b addr n prior)
 (if (zp n) 0 (4vec-concat (1- n) (ts-kbus-source v b addr (1- n) prior) (ts-kcell-bit v b (1- n) addr prior))))
(local (defthmd ts-kbus-low-bit
 (equal (svex-eval (svex-call 'partsel (list 0 1 x)) env) (4vec-part-select 0 1 (svex-eval x env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-kbus-bank-binary (bitp (ts-krd-bank ell)) :hints (("Goal" :in-theory (enable ts-krd-bank bitp)))))
(local (defthmd ts-kbus-original-bit
 (let ((env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
 (implies (and (ts-kbus-read-p v head col inner ell r h prior) (natp p) (< p 16))
  (equal (svex-eval (svex-call 'partsel (list 0 1 (ts-krd-q v (ts-krd-bank ell) p nil))) env)
    (ts-kcell-bit v (ts-krd-bank ell) p (ts-kport-index ell col (ts-krd-row head inner)) prior))))
 :hints (("Goal" :use ((:instance ts-krd-the-two-read-clocks-deliver-the-original-cache-bit-at-arithmetic-issue (read r) (hold h)))
   :in-theory (union-theories '(ts-kbus-read-p ts-factor-rising-env ts-kbus-low-bit ts-kbus-before ts-kbus-bank-binary) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-kbus-prev
 (implies (and (posp n) (<= n 16)) (and (natp (1- n)) (< (1- n) 16) (<= (1- n) 16)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defun ts-kbus-count (n) (if (zp n) 0 (1+ (ts-kbus-count (1- n))))))
(local (defthmd ts-kbus-pack
 (let ((b (ts-krd-bank ell)) (env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
 (implies (and (ts-kbus-read-p v head col inner ell r h prior) (natp n) (<= n 16))
   (equal (svex-eval (ts-kbus-word-form v b n) env) (ts-kbus-source v b (ts-kport-index ell col (ts-krd-row head inner)) n prior))))
 :hints (("Goal" :induct (ts-kbus-count n) :in-theory (union-theories '((:induction ts-kbus-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-kbus-prev (:instance ts-kbus-original-bit (p (1- n))))
    :in-theory (union-theories '(ts-kbus-word-form ts-kbus-source ts-row-eval-constant-width-concat posp natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-kbus-word-form ts-kbus-source ts-row-eval-of-integer natp zp (:e integerp) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-selects
 (implies (bitp (svex-eval select env))
   (equal (svex-eval (svex-call '?* (list select yes no)) env) (if (equal (svex-eval select env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-?* 3vec-?* 4vec-fix)))))
(defthmd ts-kbus-the-physical-cache-multiplexer-presents-all-sixteen-original-bits-at-issue
 (let ((env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
 (implies (ts-kbus-read-p v head col inner ell r h prior)
   (equal (svex-eval (ts-kbus-mux v) env) (ts-kbus-source v (ts-krd-bank ell) (ts-kport-index ell col (ts-krd-row head inner)) 16 prior))))
 :hints (("Goal" :use (ts-kbus-the-second-cache-read-clock-retains-the-fetched-bank-selector (:instance ts-kbus-pack (n 16)))
    :cases ((< ell 4)) :in-theory (union-theories '(ts-kbus-mux ts-kbus-selects ts-krd-bank (:e natp) (:e bitp) (:e <) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-kbus-dsp-checks
 (implies (and (booleanp v) (booleanp high)) (equal (svex-eval (ts-kbus-dsp-port v high t) env) (svex-eval (ts-kbus-dsp-port v high nil) env)))
 :hints (("Goal" :use (ts-kbus-key-dsp-high ts-kbus-key-dsp-low ts-kbus-value-dsp-high ts-kbus-value-dsp-low)
     :cases (v high) :in-theory (union-theories '(booleanp) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-cursor-issue
 (implies (ts-factor-clock-p (ts-krd-pc v) 2 env) (equal (svex-eval (ts-factor-cursor (ts-krd-pc v) 2) env) 1))
 :hints (("Goal" :use ((:instance ts-kbus-cursor-value (pc (ts-krd-pc v)) (age 2)))
    :in-theory (union-theories '(ts-krd-pc (:e natp)) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-dsp-guard
 (implies (and (ts-factor-clock-p (ts-krd-pc v) 2 env) (unsigned-byte-p 16 (svex-eval (ts-kbus-mux v) env))
    (unsigned-byte-p 1 (svex-eval (ts-kbus-select v nil) env)))
  (equal (svex-eval (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) 2) (ts-head-clock-sized 16 (ts-kbus-mux v))
     (ts-head-clock-sized 1 (ts-kbus-select v nil)))) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-kbus-cursor-issue ts-product-clock-defined-size-makes-the-test-true ts-kbus-eval-bitand
     m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal)
      (:e endp) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))))))
(local (defthmd ts-kbus-numeric-sign
 (implies (integerp (svex-eval form env)) (equal (svex-eval (svex-call 'signx (list 16 form)) env) (logext 16 (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(defthmd ts-kbus-the-attention-dsp-input-is-the-sign-extended-sixteen-bit-cache-word
 (implies (and (booleanp v) (booleanp high) (ts-factor-clock-p (ts-krd-pc v) 2 env)
    (unsigned-byte-p 16 (svex-eval (ts-kbus-mux v) env)) (unsigned-byte-p 1 (svex-eval (ts-kbus-select v nil) env)))
   (equal (svex-eval (ts-factor-dsp high nil t) env) (loghead 36 (logext 16 (svex-eval (ts-kbus-mux v) env)))))
 :hints (("Goal" :use (ts-kbus-dsp-checks ts-kbus-dsp-guard) :in-theory (union-theories '(ts-kbus-dsp-port ts-kbus-select-true
   ts-kbus-factor-b ts-kbus-numeric-sign ts-rng-width-on-an-integer (:t logext) acl2::unsigned-byte-p-forward (:e natp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-kbus-original (v head col inner ell prior)
 (ts-kbus-source v (ts-krd-bank ell) (ts-kport-index ell col (ts-krd-row head inner)) 16 prior))
(local (defthmd ts-kbus-bank-sized (unsigned-byte-p 1 (ts-krd-bank ell)) :hints (("Goal" :in-theory (enable ts-krd-bank)))))
(defthmd ts-kbus-the-multiplier-captures-the-original-key-or-value-for-this-attention-head-and-position
 (let* ((before (ts-row-state-after (ts-row-state-after prior r) h)) (env (ts-qn-env issue before))
        (word (ts-kbus-original v head col inner ell prior)))
  (implies (and (ts-kbus-read-p v head col inner ell r h prior) (ts-qn-bits-p issue) (ts-factor-clock-p (ts-krd-pc v) 2 env)
                (booleanp high) (unsigned-byte-p 16 word))
   (equal (svex-eval (ts-factor-dsp high nil nil) (ts-factor-rising-env issue next before)) (loghead 36 (logext 16 word)))))
 :hints (("Goal" :use (ts-kbus-the-second-cache-read-clock-retains-the-fetched-bank-selector
   ts-kbus-the-physical-cache-multiplexer-presents-all-sixteen-original-bits-at-issue
   (:instance ts-kbus-the-attention-dsp-input-is-the-sign-extended-sixteen-bit-cache-word
      (env (ts-factor-rising-env h issue (ts-row-state-after prior r))))
   (:instance ts-factor-four-dsp-input-registers-follow-the-fitted-clock (a nil) (p issue) (q next) (prior (ts-row-state-after (ts-row-state-after prior r) h))))
  :in-theory (union-theories '(ts-kbus-original ts-factor-rising-env ts-kbus-read-p ts-kbus-bank-sized (:e booleanp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
