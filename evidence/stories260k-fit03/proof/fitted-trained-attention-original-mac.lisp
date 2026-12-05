; Trace the two original attention factors and the original accumulator to the complete dot-product update at the store clock.
(in-package "SV")
(include-book "fitted-trained-attention-original-products" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-asum-age (stage) (case stage (:acc 3) (:add 4) (:hold5 5) (otherwise 6)))
(defun ts-asum-act (stage next) (if (eq stage :acc) (ts-norm-a "accumulator" next) (ts-mp-mac next)))
(defun ts-asum-ref (stage)
  (if (eq stage :add) (s14-public-limit-term 64 (svex-call '+ (list (ts-norm-a "accumulator" nil) (ts-norm-a "product" nil))))
    (ts-asum-act stage nil)))
(defun ts-asum-guard (v stage)
 (m5d-vg-all (list (ts-factor-cursor (ts-krd-pc v) (ts-asum-age stage))
   (ts-head-clock-sized 64 (if (eq stage :add) (ts-norm-a "accumulator" nil) (ts-asum-act stage nil)))
   (if (eq stage :add) (ts-head-clock-sized 64 (ts-norm-a "product" nil)) 1))))
(defun ts-asum-port (v stage actual)
 (ts-qd-selected (ts-asum-guard v stage) (if actual (ts-asum-act stage t) (ts-asum-ref stage))))
(ts-factor-compare (ts-asum-port nil :acc t) (ts-asum-port nil :acc nil) ts-asum-key-acc)
(ts-factor-compare (ts-asum-port nil :add t) (ts-asum-port nil :add nil) ts-asum-key-add)
(ts-factor-compare (ts-asum-port nil :hold5 t) (ts-asum-port nil :hold5 nil) ts-asum-key-hold5)
(ts-factor-compare (ts-asum-port nil :hold6 t) (ts-asum-port nil :hold6 nil) ts-asum-key-hold6)
(ts-factor-compare (ts-asum-port t :acc t) (ts-asum-port t :acc nil) ts-asum-value-acc)
(ts-factor-compare (ts-asum-port t :add t) (ts-asum-port t :add nil) ts-asum-value-add)
(ts-factor-compare (ts-asum-port t :hold5 t) (ts-asum-port t :hold5 nil) ts-asum-value-hold5)
(ts-factor-compare (ts-asum-port t :hold6 t) (ts-asum-port t :hold6 nil) ts-asum-value-hold6)

(local (defthmd ts-asum-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-asum-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-asum-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-asum-known-equality m5d-vg-all ts-asum-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-asum-mac-follows
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-cases
 (implies (and (booleanp v) (member-equal stage '(:acc :add :hold5 :hold6)))
   (equal (svex-eval (ts-asum-port v stage t) env) (svex-eval (ts-asum-port v stage nil) env)))
 :hints (("Goal" :cases (v) :use (ts-asum-key-acc ts-asum-key-add ts-asum-key-hold5 ts-asum-key-hold6
      ts-asum-value-acc ts-asum-value-add ts-asum-value-hold5 ts-asum-value-hold6)
   :in-theory (union-theories '(booleanp member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defun ts-asum-data-p (stage env)
 (and (unsigned-byte-p 64 (svex-eval (if (eq stage :add) (ts-norm-a "accumulator" nil) (ts-asum-act stage nil)) env))
      (or (not (eq stage :add)) (unsigned-byte-p 64 (svex-eval (ts-norm-a "product" nil) env)))))
(local (defthmd ts-asum-ready
 (implies (and (ts-factor-clock-p (ts-krd-pc v) (ts-asum-age stage) env) (ts-asum-data-p stage env))
    (equal (svex-eval (ts-asum-guard v stage) env) 1))
 :hints (("Goal" :use ((:instance ts-asum-cursor-value (pc (ts-krd-pc v)) (age (ts-asum-age stage))))
  :in-theory (union-theories '(ts-asum-guard ts-asum-age ts-asum-data-p ts-krd-pc ts-product-clock-defined-size-makes-the-test-true
     ts-asum-eval-bitand m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e natp) (:e integerp) (:e 4vec-bitand)
     (:e car) (:e cdr) (:e endp) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-port-result
 (implies (and (booleanp v) (member-equal stage '(:acc :add :hold5 :hold6)) (ts-factor-clock-p (ts-krd-pc v) (ts-asum-age stage) env)
     (ts-asum-data-p stage env))
   (equal (svex-eval (ts-asum-act stage t) env) (svex-eval (ts-asum-ref stage) env)))
 :hints (("Goal" :use (ts-asum-cases ts-asum-ready) :in-theory (union-theories '(ts-asum-port ts-asum-select-true) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-register-follows
 (implies (and (ts-qn-bits-p p) (member-equal name '("accumulator" "product")))
  (equal (svex-eval (ts-norm-a name nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-norm-a name t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (path (cons "core" name)) (width 64)))
    :in-theory (union-theories '(ts-norm-a member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp)
         (:e natp) (:e cons) (:e ts-head-weight-path-compatible-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-next
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-asum-act stage nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-asum-act stage t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-asum-act ts-asum-mac-follows ts-asum-register-follows (:e member-equal)) (theory 'minimal-theory))))))
(local (defthmd ts-asum-numeric-plus
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
  (equal (svex-eval (svex-call '+ (list a b)) env) (+ (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-plus 4vec-p-when-integerp)))))
(defthmd ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
 (let* ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
 (implies (and (booleanp v) (member-equal stage '(:acc :add :hold5 :hold6)) (ts-qn-bits-p p)
     (ts-factor-clock-p (ts-krd-pc v) (ts-asum-age stage) env) (ts-asum-data-p stage env))
  (equal (svex-eval (ts-asum-act stage nil) next)
         (if (eq stage :add) (loghead 64 (+ (svex-eval (ts-norm-a "accumulator" nil) env) (svex-eval (ts-norm-a "product" nil) env)))
           (svex-eval (ts-asum-act stage nil) env)))))
 :hints (("Goal" :use ((:instance ts-asum-port-result (env (ts-qn-env p prior))))
     :in-theory (union-theories '(ts-asum-next ts-asum-ref ts-asum-data-p ts-asum-numeric-plus ts-rng-width-on-an-integer
          acl2::unsigned-byte-p-forward (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-asum-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-asum-adjacent
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-asum-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-asum-window-p (v head col inner ell pins prior)
 (and (ts-adp-product-p v head col inner ell (nth 0 pins) (nth 1 pins) (nth 2 pins) prior)
      (ts-adp-read-p v t head col inner (nth 0 pins) (nth 1 pins) (nth 2 pins) prior)
      (ts-qn-bits-p (nth 3 pins)) (ts-factor-clock-p (ts-krd-pc v) 3 (ts-mp-env-at 3 pins prior))
      (ts-qn-bits-p (nth 4 pins)) (ts-factor-clock-p (ts-krd-pc v) 4 (ts-mp-env-at 4 pins prior))
      (ts-qn-bits-p (nth 5 pins)) (ts-factor-clock-p (ts-krd-pc v) 5 (ts-mp-env-at 5 pins prior))
      (ts-qn-bits-p (nth 6 pins)) (ts-factor-clock-p (ts-krd-pc v) 6 (ts-mp-env-at 6 pins prior))))
(defun ts-asum-accumulator (v head col inner prior)
 (loghead 64 (logext (ts-adp-width v t) (ts-adp-original v t head col inner prior))))
(local (defthmd ts-asum-initial-state
 (equal (ts-adp-before-issue (nth 0 pins) (nth 1 pins) prior) (ts-mp-state-at 2 pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-adp-before-issue (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-asum-starts-with-originals
 (implies (ts-asum-window-p v head col inner ell pins prior)
  (and (equal (svex-eval (ts-norm-a "accumulator" nil) (ts-mp-env-at 3 pins prior)) (ts-asum-accumulator v head col inner prior))
       (equal (svex-eval (ts-norm-a "product" t) (ts-mp-env-at 3 pins prior)) (ts-adp-product v head col inner ell prior))))
 :hints (("Goal" :use ((:instance ts-asum-adjacent (i 2))
   (:instance ts-adp-the-two-attention-accumulators-latch-the-original-signed-working-memory-word
    (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)) (next (nth 3 pins)))
   (:instance ts-adp-the-four-attention-clocks-multiply-the-original-query-and-key-or-probability-and-value
    (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)) (next (nth 3 pins))))
  :in-theory (union-theories '(ts-asum-window-p ts-asum-initial-state ts-asum-accumulator (:e binary-+) (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-product-next
 (implies (ts-qn-bits-p (nth 3 pins))
   (equal (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 4 pins prior)) (svex-eval (ts-norm-a "product" t) (ts-mp-env-at 3 pins prior))))
 :hints (("Goal" :use ((:instance ts-asum-register-follows (name "product") (p (nth 3 pins)) (q (nth 4 pins)) (prior (ts-mp-state-at 3 pins prior)))
     (:instance ts-asum-adjacent (i 3)))
   :in-theory (union-theories '(ts-mp-env-at (:e binary-+) (:e natp) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-edge-3
 (implies (and (booleanp v) (ts-qn-bits-p (nth 3 pins)) (ts-factor-clock-p (ts-krd-pc v) 3 (ts-mp-env-at 3 pins prior))
          (ts-asum-data-p :acc (ts-mp-env-at 3 pins prior)))
   (equal (svex-eval (ts-asum-act :acc nil) (ts-mp-env-at 4 pins prior))
     (svex-eval (ts-asum-act :acc nil) (ts-mp-env-at 3 pins prior))))
 :hints (("Goal" :use ((:instance ts-asum-adjacent (i 3))
      (:instance ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
      (stage :acc) (p (nth 3 pins)) (q (nth 4 pins)) (prior (ts-mp-state-at 3 pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e ts-asum-age) (:e member-equal) (:e binary-+) (:e equal) (:e natp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-edge-4
 (implies (and (booleanp v) (ts-qn-bits-p (nth 4 pins)) (ts-factor-clock-p (ts-krd-pc v) 4 (ts-mp-env-at 4 pins prior))
          (ts-asum-data-p :add (ts-mp-env-at 4 pins prior)))
   (equal (svex-eval (ts-asum-act :add nil) (ts-mp-env-at 5 pins prior))
     (loghead 64 (+ (svex-eval (ts-norm-a "accumulator" nil) (ts-mp-env-at 4 pins prior))
                   (svex-eval (ts-norm-a "product" nil) (ts-mp-env-at 4 pins prior))))))
 :hints (("Goal" :use ((:instance ts-asum-adjacent (i 4))
      (:instance ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
      (stage :add) (p (nth 4 pins)) (q (nth 5 pins)) (prior (ts-mp-state-at 4 pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e ts-asum-age) (:e member-equal) (:e binary-+) (:e equal) (:e natp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-edge-5
 (implies (and (booleanp v) (ts-qn-bits-p (nth 5 pins)) (ts-factor-clock-p (ts-krd-pc v) 5 (ts-mp-env-at 5 pins prior))
          (ts-asum-data-p :hold5 (ts-mp-env-at 5 pins prior)))
   (equal (svex-eval (ts-asum-act :hold5 nil) (ts-mp-env-at 6 pins prior))
     (svex-eval (ts-asum-act :hold5 nil) (ts-mp-env-at 5 pins prior))))
 :hints (("Goal" :use ((:instance ts-asum-adjacent (i 5))
      (:instance ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
      (stage :hold5) (p (nth 5 pins)) (q (nth 6 pins)) (prior (ts-mp-state-at 5 pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e ts-asum-age) (:e member-equal) (:e binary-+) (:e equal) (:e natp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-edge-6
 (implies (and (booleanp v) (ts-qn-bits-p (nth 6 pins)) (ts-factor-clock-p (ts-krd-pc v) 6 (ts-mp-env-at 6 pins prior))
          (ts-asum-data-p :hold6 (ts-mp-env-at 6 pins prior)))
   (equal (svex-eval (ts-asum-act :hold6 nil) (ts-mp-env-at 7 pins prior))
     (svex-eval (ts-asum-act :hold6 nil) (ts-mp-env-at 6 pins prior))))
 :hints (("Goal" :use ((:instance ts-asum-adjacent (i 6))
      (:instance ts-asum-the-attention-accumulation-and-hold-clocks-implement-the-full-sixty-four-bit-sum
      (stage :hold6) (p (nth 6 pins)) (q (nth 7 pins)) (prior (ts-mp-state-at 6 pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e ts-asum-age) (:e member-equal) (:e binary-+) (:e equal) (:e natp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-asum-window-boolean
 (implies (ts-asum-window-p v head col inner ell pins prior) (booleanp v))
 :hints (("Goal" :in-theory (union-theories '(ts-asum-window-p ts-adp-read-p) (theory 'minimal-theory))))))
(local (defthmd ts-asum-original-sizes
 (and (unsigned-byte-p 64 (ts-asum-accumulator v head col inner prior)) (unsigned-byte-p 64 (ts-adp-product v head col inner ell prior))
      (unsigned-byte-p 64 (loghead 64 (+ (ts-asum-accumulator v head col inner prior) (ts-adp-product v head col inner ell prior)))))
 :hints (("Goal" :in-theory (enable ts-asum-accumulator ts-adp-product)))))
(defun ts-asum-value (v head col inner ell prior)
 (loghead 64 (+ (ts-asum-accumulator v head col inner prior) (ts-adp-product v head col inner ell prior))))
(defthmd ts-asum-the-complete-attention-dot-product-step-at-store-uses-all-three-original-words
 (implies (ts-asum-window-p v head col inner ell pins prior)
   (equal (svex-eval (ts-mp-mac nil) (ts-mp-env-at 7 pins prior)) (ts-asum-value v head col inner ell prior)))
 :hints (("Goal" :use (ts-asum-window-boolean ts-asum-starts-with-originals ts-asum-original-sizes ts-asum-product-next
      ts-asum-edge-3 ts-asum-edge-4 ts-asum-edge-5 ts-asum-edge-6)
    :in-theory (union-theories '(ts-asum-window-p ts-asum-act ts-asum-data-p ts-asum-value (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
