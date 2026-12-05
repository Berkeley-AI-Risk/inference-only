; Follow both normalization multiplications and register transfers from activation RAM and trained gain ROM through to the physical divider inputs.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-memory-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-midseq-sites (template) (case template (94 (ts-midnorm-sites t)) (95 (ts-midnorm-sites nil)) (otherwise (list 8 65 96))))
(defun ts-midseq-gate (pc age kind)
 (m5d-vg-all (list (ts-gm-clock (ts-midseq-sites pc) age)
   (if (eq kind :clear-acc) 1 (ts-head-clock-sized (if (member-equal kind '(:fetch-den :hold-den)) 48 64) (ts-mp-source kind)))
   (if (eq kind :add) (m5d-vg-test '=== (ts-norm-a "accumulator" nil) 0) 1))))
(defun ts-midseq-output (pc age kind actual)
 (ts-qd-selected (ts-midseq-gate pc age kind) (if actual (ts-mp-actual kind) (ts-mp-source kind))))
(ts-factor-compare (ts-midseq-output 94 2 :clear-acc t) (ts-midseq-output 94 2 :clear-acc nil) ts-midseq-94-2-clear-acc)
(ts-factor-compare (ts-midseq-output 94 3 :hold-acc t) (ts-midseq-output 94 3 :hold-acc nil) ts-midseq-94-3-hold-acc)
(ts-factor-compare (ts-midseq-output 94 4 :add t) (ts-midseq-output 94 4 :add nil) ts-midseq-94-4-add)
(ts-factor-compare (ts-midseq-output 94 5 :hold-mac t) (ts-midseq-output 94 5 :hold-mac nil) ts-midseq-94-5-hold-mac)
(ts-factor-compare (ts-midseq-output 94 6 :hold-mac t) (ts-midseq-output 94 6 :hold-mac nil) ts-midseq-94-6-hold-mac)
(ts-factor-compare (ts-midseq-output 94 7 :store t) (ts-midseq-output 94 7 :store nil) ts-midseq-94-7-store)
(ts-factor-compare (ts-midseq-output 95 0 :fetch t) (ts-midseq-output 95 0 :fetch nil) ts-midseq-95-0-fetch)
(ts-factor-compare (ts-midseq-output 95 1 :hold-a t) (ts-midseq-output 95 1 :hold-a nil) ts-midseq-95-1-hold-a)
(ts-factor-compare (ts-midseq-output 95 2 :clear-acc t) (ts-midseq-output 95 2 :clear-acc nil) ts-midseq-95-2-clear-acc)
(ts-factor-compare (ts-midseq-output 95 3 :hold-acc t) (ts-midseq-output 95 3 :hold-acc nil) ts-midseq-95-3-hold-acc)
(ts-factor-compare (ts-midseq-output 95 4 :add t) (ts-midseq-output 95 4 :add nil) ts-midseq-95-4-add)
(ts-factor-compare (ts-midseq-output 95 5 :hold-mac t) (ts-midseq-output 95 5 :hold-mac nil) ts-midseq-95-5-hold-mac)
(ts-factor-compare (ts-midseq-output 95 6 :hold-mac t) (ts-midseq-output 95 6 :hold-mac nil) ts-midseq-95-6-hold-mac)
(ts-factor-compare (ts-midseq-output 95 7 :store t) (ts-midseq-output 95 7 :store nil) ts-midseq-95-7-store)
(ts-factor-compare (ts-midseq-output 96 0 :fetch t) (ts-midseq-output 96 0 :fetch nil) ts-midseq-96-0-fetch)
(ts-factor-compare (ts-midseq-output 96 1 :hold-a t) (ts-midseq-output 96 1 :hold-a nil) ts-midseq-96-1-hold-a)
(ts-factor-compare (ts-midseq-output 96 0 :fetch-den t) (ts-midseq-output 96 0 :fetch-den nil) ts-midseq-96-0-fetch-den)
(ts-factor-compare (ts-midseq-output 96 1 :hold-den t) (ts-midseq-output 96 1 :hold-den nil) ts-midseq-96-1-hold-den)

(local (defthmd ts-midseq-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-midseq-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-midseq-legal-clock-enables-the-write
 (implies (and (integer-listp (ts-midseq-sites template)) (member-equal pc (ts-midseq-sites template))
           (natp age) (ts-factor-clock-p pc age env) (ts-mp-kind-known-p kind env))
     (equal (svex-eval (ts-midseq-gate template age kind) env) 1))
 :hints (("Goal" :cases ((eq kind :add) (eq kind :clear-acc))
  :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-midseq-sites template))))
  :in-theory (union-theories '(ts-midseq-gate ts-mp-kind-known-p ts-midseq-known-equality ts-product-clock-defined-size-makes-the-test-true
     m5d-vg-all ts-midseq-eval-bitand ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e natp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr)
     (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-observe-register-in-the-following-pin-environment
 (implies (and (member-equal name '(("core" . "a_operand") ("core" . "den_operand") ("core" . "a_q")
               ("core" . "product") ("core" . "accumulator") ("core" . "mac_value_0") "mac_value"))
               (natp width) (ts-qn-bits-p p))
  (equal (svex-eval (ts-launch-word width name nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-launch-word width name t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-register-after-a-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-observe-mac-in-the-following-pin-environment
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-next-env-reads-the-clocked-value
 (implies (ts-qn-bits-p p)
    (equal (svex-eval (ts-mp-field kind) (ts-factor-rising-env p q prior)) (svex-eval (ts-mp-actual kind) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-field ts-mp-actual ts-norm-a ts-mp-den ts-div-source
     ts-midseq-observe-register-in-the-following-pin-environment ts-midseq-observe-mac-in-the-following-pin-environment ts-row-eval-of-integer
     member-equal (:e member-equal) (:e natp) (:e integerp) (:e consp) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-midseq-edge (pc age kind lemma name)
 `(defthmd ,name
    (let ((env (ts-qn-env p prior)))
    (implies (and (ts-qn-bits-p p) (member-equal pc (ts-midseq-sites ,pc)) (ts-factor-clock-p pc ,age env) (ts-mp-kind-known-p ,kind env))
       (equal (svex-eval (ts-mp-field ,kind) (ts-factor-rising-env p q prior)) (svex-eval (ts-mp-source ,kind) env))))
    :hints (("Goal" :use ((:instance ,lemma (env (ts-qn-env p prior)))
              (:instance ts-midseq-legal-clock-enables-the-write (template ,pc) (age ,age) (kind ,kind) (env (ts-qn-env p prior)))
              (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-midseq-gate ,pc ,age ,kind)) (rhs (ts-mp-source ,kind)))
              (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-midseq-gate ,pc ,age ,kind)) (rhs (ts-mp-actual ,kind))))
       :in-theory (union-theories '(ts-midseq-next-env-reads-the-clocked-value ts-midseq-output ts-qd-selected (:e ts-midseq-sites) (:e integer-listp) (:e natp) (:e equal)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))
(ts-midseq-edge 94 2 :clear-acc ts-midseq-94-2-clear-acc ts-midseq-clock-94-2-clear-acc)
(ts-midseq-edge 94 3 :hold-acc ts-midseq-94-3-hold-acc ts-midseq-clock-94-3-hold-acc)
(ts-midseq-edge 94 4 :add ts-midseq-94-4-add ts-midseq-clock-94-4-add)
(ts-midseq-edge 94 5 :hold-mac ts-midseq-94-5-hold-mac ts-midseq-clock-94-5-hold-mac)
(ts-midseq-edge 94 6 :hold-mac ts-midseq-94-6-hold-mac ts-midseq-clock-94-6-hold-mac)
(ts-midseq-edge 94 7 :store ts-midseq-94-7-store ts-midseq-clock-94-7-store)
(ts-midseq-edge 95 0 :fetch ts-midseq-95-0-fetch ts-midseq-clock-95-0-fetch)
(ts-midseq-edge 95 1 :hold-a ts-midseq-95-1-hold-a ts-midseq-clock-95-1-hold-a)
(ts-midseq-edge 95 2 :clear-acc ts-midseq-95-2-clear-acc ts-midseq-clock-95-2-clear-acc)
(ts-midseq-edge 95 3 :hold-acc ts-midseq-95-3-hold-acc ts-midseq-clock-95-3-hold-acc)
(ts-midseq-edge 95 4 :add ts-midseq-95-4-add ts-midseq-clock-95-4-add)
(ts-midseq-edge 95 5 :hold-mac ts-midseq-95-5-hold-mac ts-midseq-clock-95-5-hold-mac)
(ts-midseq-edge 95 6 :hold-mac ts-midseq-95-6-hold-mac ts-midseq-clock-95-6-hold-mac)
(ts-midseq-edge 95 7 :store ts-midseq-95-7-store ts-midseq-clock-95-7-store)
(ts-midseq-edge 96 0 :fetch ts-midseq-96-0-fetch ts-midseq-clock-96-0-fetch)
(ts-midseq-edge 96 1 :hold-a ts-midseq-96-1-hold-a ts-midseq-clock-96-1-hold-a)
(ts-midseq-edge 96 0 :fetch-den ts-midseq-96-0-fetch-den ts-midseq-clock-96-0-fetch-den)
(ts-midseq-edge 96 1 :hold-den ts-midseq-96-1-hold-den ts-midseq-clock-96-1-hold-den)



(defun ts-midseq-pc-at (base slot)
 (let ((delta (cond ((< slot 8) 0) ((< slot 16) 1) (t 2))))
    (+ (case base (6 6) (63 63) (otherwise 94)) delta)))
(defun ts-midseq-prefix-p (n base pins prior)
 (if (zp n) t (let ((i (1- n)))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-midseq-pc-at base i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))
        (ts-midseq-prefix-p i base pins prior)))))
(local (defun ts-midseq-count (n) (if (zp n) 0 (1+ (ts-midseq-count (1- n))))))
(local (defthmd ts-midseq-prefix-clock
 (implies (and (natp n) (natp i) (< i n) (ts-midseq-prefix-p n base pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-midseq-pc-at base i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-midseq-count n) :in-theory (union-theories '((:induction ts-midseq-count) ts-midseq-prefix-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-midseq-following-environment
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-midseq-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-edge-between-named-clocks
 (implies (and (natp i) (ts-qn-bits-p (nth i pins))
      (member-equal name '(("core" . "a_operand") ("core" . "den_operand") ("core" . "a_q")
               ("core" . "product") ("core" . "accumulator") ("core" . "mac_value_0") "mac_value")) (natp width))
    (equal (svex-eval (ts-launch-word width name nil) (ts-mp-env-at (1+ i) pins prior))
           (svex-eval (ts-launch-word width name t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-midseq-observe-register-in-the-following-pin-environment
         (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))) ts-midseq-following-environment)
    :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-midseq-index-edge (slot kind edge name)
 `(local (defthmd ,name
    (implies (and (ts-midseq-prefix-p 18 base pins prior) (ts-mp-kind-known-p ,kind (ts-mp-env-at ,slot pins prior)))
       (equal (svex-eval (ts-mp-field ,kind) (ts-mp-env-at ,(1+ slot) pins prior)) (svex-eval (ts-mp-source ,kind) (ts-mp-env-at ,slot pins prior))))
   :hints (("Goal" :cases ((equal base 6) (equal base 63)) :use ((:instance ,edge (pc (ts-midseq-pc-at base ,slot)) (p (nth ,slot pins)) (q (nth ,(1+ slot) pins)) (prior (ts-mp-state-at ,slot pins prior)))
                               (:instance ts-midseq-prefix-clock (n 18) (i ,slot)) (:instance ts-midseq-following-environment (i ,slot)))
       :in-theory (union-theories '(ts-mp-env-at ts-midseq-pc-at ts-midseq-sites ts-midnorm-sites member-equal (:e member-equal) (:e car) (:e cdr) (:e consp) (:e endp) (:e ts-mp-age-at) (:e binary-+) (:e natp) (:e <) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-midseq-index-edge 2 :clear-acc ts-midseq-clock-94-2-clear-acc ts-midseq-slot-2-clear-acc)
(ts-midseq-index-edge 3 :hold-acc ts-midseq-clock-94-3-hold-acc ts-midseq-slot-3-hold-acc)
(ts-midseq-index-edge 4 :add ts-midseq-clock-94-4-add ts-midseq-slot-4-add)
(ts-midseq-index-edge 5 :hold-mac ts-midseq-clock-94-5-hold-mac ts-midseq-slot-5-hold-mac)
(ts-midseq-index-edge 6 :hold-mac ts-midseq-clock-94-6-hold-mac ts-midseq-slot-6-hold-mac)
(ts-midseq-index-edge 7 :store ts-midseq-clock-94-7-store ts-midseq-slot-7-store)
(ts-midseq-index-edge 8 :fetch ts-midseq-clock-95-0-fetch ts-midseq-slot-8-fetch)
(ts-midseq-index-edge 9 :hold-a ts-midseq-clock-95-1-hold-a ts-midseq-slot-9-hold-a)
(ts-midseq-index-edge 10 :clear-acc ts-midseq-clock-95-2-clear-acc ts-midseq-slot-10-clear-acc)
(ts-midseq-index-edge 11 :hold-acc ts-midseq-clock-95-3-hold-acc ts-midseq-slot-11-hold-acc)
(ts-midseq-index-edge 12 :add ts-midseq-clock-95-4-add ts-midseq-slot-12-add)
(ts-midseq-index-edge 13 :hold-mac ts-midseq-clock-95-5-hold-mac ts-midseq-slot-13-hold-mac)
(ts-midseq-index-edge 14 :hold-mac ts-midseq-clock-95-6-hold-mac ts-midseq-slot-14-hold-mac)
(ts-midseq-index-edge 15 :store ts-midseq-clock-95-7-store ts-midseq-slot-15-store)
(ts-midseq-index-edge 16 :fetch ts-midseq-clock-96-0-fetch ts-midseq-slot-16-fetch)
(ts-midseq-index-edge 17 :hold-a ts-midseq-clock-96-1-hold-a ts-midseq-slot-17-hold-a)
(ts-midseq-index-edge 16 :fetch-den ts-midseq-clock-96-0-fetch-den ts-midseq-slot-16-fetch-den)
(ts-midseq-index-edge 17 :hold-den ts-midseq-clock-96-1-hold-den ts-midseq-slot-17-hold-den)



(local (defthmd ts-midseq-the-predivision-sites-hold-the-scalar
 (implies (and (natp i) (< i 16)) (member-equal (ts-midseq-pc-at base i) *ts-midram-scalar-hold-sites*))
 :hints (("Goal" :cases ((< i 8) (equal base 6) (equal base 63)) :in-theory (enable ts-midseq-pc-at)))))
(local (defthmd ts-midseq-one-clock-keeps-the-scalar
 (implies (and (natp i) (< i 16) (ts-midseq-prefix-p 18 base pins prior)
      (unsigned-byte-p 48 (ts-mp-at i (ts-rms-ss t nil))))
  (equal (ts-mp-at (1+ i) (ts-rms-ss t nil)) (ts-mp-at i (ts-rms-ss t nil))))
 :hints (("Goal" :use ((:instance ts-midseq-prefix-clock (n 18)) ts-midseq-the-predivision-sites-hold-the-scalar
    ts-midseq-following-environment
    (:instance ts-midram-the-physical-scalar-latch-is-held-on-every-live-root-gain-and-scale-clock
     (pc (ts-midseq-pc-at base i)) (age (ts-mp-age-at i)) (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midseq-the-scalar-at-row-entry-is-retained-through-both-normalization-multiplications
 (implies (and (natp n) (<= n 16) (ts-midseq-prefix-p 18 base pins prior) (unsigned-byte-p 48 (ts-mp-at 0 (ts-rms-ss t nil))))
    (equal (ts-mp-at n (ts-rms-ss t nil)) (ts-mp-at 0 (ts-rms-ss t nil))))
 :hints (("Goal" :induct (ts-midseq-count n)
     :in-theory (union-theories '((:induction ts-midseq-count) natp zp (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
     :do-not '(preprocess generalize eliminate-destructors))
     ("Subgoal *1/2" :use ((:instance ts-midseq-one-clock-keeps-the-scalar (i (1- n))))
      :in-theory (union-theories '(natp zp fix-of-number unicity-of-0 acl2::fold-consts-in-+
         (:e binary-+) (:e <) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)))))


(defun ts-midseq-row-prefix-p (base pins prior)
 (and (ts-midseq-prefix-p 18 base pins prior) (unsigned-byte-p 48 (ts-mp-at 0 (ts-rms-ss t nil)))))
(local (defthmd ts-midseq-product-at-4
 (implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
   (equal (ts-mp-at 4 (ts-norm-a "product" nil)) (ts-mp-product-word 94 (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :cases ((equal base 6) (equal base 63)) :use ((:instance ts-midnorm-two-executed-clocks-compute-the-gain-or-scale-product-at-each-normalization
         (gain t) (pc (ts-midseq-pc-at base 2)) (p (nth 2 pins)) (q (nth 3 pins)) (prior (ts-mp-state-at 2 pins prior)))
         (:instance ts-midseq-the-scalar-at-row-entry-is-retained-through-both-normalization-multiplications (n 2))
         (:instance ts-midseq-following-environment (i 2))
         (:instance ts-midseq-prefix-clock (i 2) (n 18)) (:instance ts-midseq-prefix-clock (i 3) (n 18))
         (:instance ts-midseq-edge-between-named-clocks (i 3) (name '("core" . "product")) (width 64)))
  :in-theory (union-theories '(ts-norm-a ts-mp-product-word ts-mp-env-at ts-midseq-row-prefix-p ts-midseq-pc-at ts-midnorm-sites (:e member-equal) (:e booleanp) (:e ts-mp-age-at)
        (:e member-equal) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-retirement-at-8
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 64 (ts-mp-at 4 (ts-norm-a "product" nil))))
     (equal (ts-mp-at 8 (ts-norm-a "a_q" nil)) (ts-mp-at 4 (ts-norm-a "product" nil))))
 :hints (("Goal" :use (ts-midseq-slot-2-clear-acc ts-midseq-slot-3-hold-acc ts-midseq-slot-4-add
                       ts-midseq-slot-5-hold-mac ts-midseq-slot-6-hold-mac ts-midseq-slot-7-store)
       :in-theory (union-theories '(ts-midseq-row-prefix-p ts-mp-kind-known-p ts-mp-field ts-mp-source ts-row-eval-of-integer (:e member-equal) (:e integerp) (:e equal)
           (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-product-at-12
 (implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior)))
   (equal (ts-mp-at 12 (ts-norm-a "product" nil)) (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior))))
 :hints (("Goal" :cases ((equal base 6) (equal base 63)) :use ((:instance ts-midnorm-two-executed-clocks-compute-the-gain-or-scale-product-at-each-normalization
         (gain nil) (pc (ts-midseq-pc-at base 10)) (p (nth 10 pins)) (q (nth 11 pins)) (prior (ts-mp-state-at 10 pins prior)))
         (:instance ts-midseq-the-scalar-at-row-entry-is-retained-through-both-normalization-multiplications (n 10))
         (:instance ts-midseq-following-environment (i 10))
         (:instance ts-midseq-prefix-clock (i 10) (n 18)) (:instance ts-midseq-prefix-clock (i 11) (n 18))
         (:instance ts-midseq-edge-between-named-clocks (i 11) (name '("core" . "product")) (width 64)))
  :in-theory (union-theories '(ts-norm-a ts-mp-product-word ts-mp-env-at ts-midseq-row-prefix-p ts-midseq-pc-at ts-midnorm-sites (:e member-equal) (:e booleanp) (:e ts-mp-age-at)
        (:e member-equal) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-retirement-at-16
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 64 (ts-mp-at 12 (ts-norm-a "product" nil))))
     (equal (ts-mp-at 16 (ts-norm-a "a_q" nil)) (ts-mp-at 12 (ts-norm-a "product" nil))))
 :hints (("Goal" :use (ts-midseq-slot-10-clear-acc ts-midseq-slot-11-hold-acc ts-midseq-slot-12-add
                       ts-midseq-slot-13-hold-mac ts-midseq-slot-14-hold-mac ts-midseq-slot-15-store)
       :in-theory (union-theories '(ts-midseq-row-prefix-p ts-mp-kind-known-p ts-mp-field ts-mp-source ts-row-eval-of-integer (:e member-equal) (:e integerp) (:e equal)
           (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-fetch-at-8
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 64 (ts-mp-at 8 (ts-norm-a "a_q" nil))))
    (equal (ts-mp-at 10 (ts-div-source :a)) (ts-mp-at 8 (ts-norm-a "a_q" nil))))
 :hints (("Goal" :use (ts-midseq-slot-8-fetch ts-midseq-slot-9-hold-a)
   :in-theory (union-theories '(ts-midseq-row-prefix-p ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-fetch-at-16
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 64 (ts-mp-at 16 (ts-norm-a "a_q" nil))))
    (equal (ts-mp-at 18 (ts-div-source :a)) (ts-mp-at 16 (ts-norm-a "a_q" nil))))
 :hints (("Goal" :use (ts-midseq-slot-16-fetch ts-midseq-slot-17-hold-a)
   :in-theory (union-theories '(ts-midseq-row-prefix-p ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-fetch-den-at-16
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 48 (ts-mp-at 16 (ts-mp-den t nil))))
    (equal (ts-mp-at 18 (ts-mp-den nil nil)) (ts-mp-at 16 (ts-mp-den t nil))))
 :hints (("Goal" :use (ts-midseq-slot-16-fetch-den ts-midseq-slot-17-hold-den)
   :in-theory (union-theories '(ts-midseq-row-prefix-p ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

; Use signed widths to show the activation, weight and scale fit the divider numerator exactly.
(local (defthmd ts-midseq-the-gained-activation-fits
 (implies (and (signed-byte-p 16 a) (signed-byte-p 10 b)) (signed-byte-p 26 (* a b)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))
(local (fgl::def-fgl-thm ts-midseq-sized-extensions
 (and (equal (logext 47 (logext 16 a)) (logext 16 a))
      (equal (logext 33 (logext 10 b)) (logext 10 b))
      (equal (logext 47 (loghead 64 (logext 26 w))) (logext 26 w))) :rule-classes nil))
(local (defthm ts-midseq-operand-extensions
 (and (equal (logext 47 (logext 16 a)) (logext 16 a)) (equal (logext 33 (logext 10 b)) (logext 10 b))
      (implies (signed-byte-p 26 w) (equal (logext 47 (loghead 64 w)) w)))
 :hints (("Goal" :use (ts-midseq-sized-extensions) :in-theory (union-theories '(acl2::logext-identity (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(local (defthmd ts-midseq-gain-product-and-size
 (and (equal (ts-mp-product-word 94 (ts-mp-env-at 2 pins prior)) (loghead 64 (ts-mp-gained-value pins prior)))
      (signed-byte-p 26 (ts-mp-gained-value pins prior)))
 :hints (("Goal" :use ((:instance ts-midseq-operand-extensions
       (a (svex-eval (ts-factor-x) (ts-mp-env-at 2 pins prior))) (b (svex-eval (ts-head-arithmetic-field :weight) (ts-mp-env-at 2 pins prior))) (w 0)))
  :in-theory (union-theories '(ts-mp-product-word ts-factor-x-value ts-factor-y-value ts-mp-gained-value ts-midseq-the-gained-activation-fits
     bitops::signed-byte-p-of-logext (:e nfix) (:e posp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-first-multiply-reaches-the-scaling-input
 (implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
   (equal (ts-mp-at 10 (ts-div-source :a)) (loghead 64 (ts-mp-gained-value pins prior))))
 :hints (("Goal" :use (ts-midseq-product-at-4 ts-midseq-retirement-at-8 ts-midseq-fetch-at-8)
     :in-theory (union-theories '(ts-midseq-gain-product-and-size bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-scaling-product
 (implies (equal (ts-mp-at 10 (ts-div-source :a)) (loghead 64 (ts-mp-gained-value pins prior)))
   (and (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior))
        (equal (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior)) (loghead 64 (* (ts-mp-gained-value pins prior) 512)))))
 :hints (("Goal" :use (ts-midseq-gain-product-and-size (:instance ts-midseq-operand-extensions (a 0) (b 0) (w (ts-mp-gained-value pins prior))))
   :in-theory (union-theories '(ts-factor-data-p ts-mp-product-word ts-factor-x-value ts-factor-y-value bitops::unsigned-byte-p-of-loghead
      (:e logext) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midseq-sized-product
 (unsigned-byte-p 64 (ts-mp-product-word pc env))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-product-word bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-midseq-product-and-retirement-of-scaling
 (implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior)))
   (and (equal (ts-mp-at 16 (ts-norm-a "a_q" nil)) (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior)))
        (unsigned-byte-p 64 (ts-mp-at 16 (ts-norm-a "a_q" nil)))))
 :hints (("Goal" :use (ts-midseq-retirement-at-16) :in-theory (union-theories '(ts-midseq-product-at-12 ts-midseq-sized-product)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midseq-the-physical-divide-issues-the-gain-weighted-activation-times-512
 (implies (and (ts-midseq-row-prefix-p base pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
    (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (ts-mp-gained-value pins prior) 512))))
 :hints (("Goal" :use (ts-midseq-first-multiply-reaches-the-scaling-input ts-midseq-scaling-product ts-midseq-product-and-retirement-of-scaling ts-midseq-fetch-at-16)
  :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midseq-the-physical-divide-issues-the-preceding-denominator-register
 (implies (and (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 48 (ts-mp-at 16 (ts-mp-den t nil))))
    (equal (ts-mp-at 18 (ts-div-source :den)) (ts-mp-at 16 (ts-mp-den t nil))))
 :hints (("Goal" :use (ts-midseq-fetch-den-at-16) :in-theory (union-theories '(ts-mp-den ts-div-source (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))


(defconst *ts-midseq-multiply-sites* '(6 7 63 64 94 95))
(defun ts-midseq-den-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-midseq-multiply-sites*) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
    (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-control-cancel-form) 0)
    (ts-head-clock-sized 48 (ts-mp-den t nil)))))
(defun ts-midseq-den-transfer (actual)
 (ts-qd-selected (ts-midseq-den-guard) (ts-mp-den t actual)))
(ts-factor-compare (ts-midseq-den-transfer t) (ts-midseq-den-transfer nil) ts-midseq-the-fitted-denominator-is-held-through-both-multiplies)
(local (defthmd ts-midseq-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-midseq-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-midseq-known-equality ts-midseq-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-midseq-den-guard-is-active
 (implies (and (member-equal pc *ts-midseq-multiply-sites*) (ts-factor-clock-p pc age env)
               (unsigned-byte-p 48 (svex-eval (ts-mp-den t nil) env)))
    (equal (svex-eval (ts-midseq-den-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-midseq-den-guard ts-midseq-sites-equality ts-factor-clock-p
      ts-midseq-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-midseq-eval-bitand
      ts-row-eval-of-integer (:e natp) (:e integer-listp) (:e integerp) (:e 4vec-bitand) (:e equal) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midseq-the-physical-denominator-is-held-on-every-gain-and-scaling-clock
 (let ((env (ts-qn-env p prior)) (next (ts-factor-rising-env p q prior)))
  (implies (and (member-equal pc *ts-midseq-multiply-sites*) (ts-qn-bits-p p) (ts-factor-clock-p pc age env)
          (unsigned-byte-p 48 (svex-eval (ts-mp-den t nil) env)))
    (equal (svex-eval (ts-mp-den t nil) next) (svex-eval (ts-mp-den t nil) env))))
 :hints (("Goal" :use ((:instance ts-midseq-den-guard-is-active (env (ts-qn-env p prior)))
     (:instance ts-midseq-the-fitted-denominator-is-held-through-both-multiplies (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midseq-den-guard)) (rhs (ts-mp-den t nil)) (env (ts-qn-env p prior)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-midseq-den-guard)) (rhs (ts-mp-den t t)) (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-midseq-den-transfer ts-qd-selected ts-mp-den ts-rad-a-physical-state-word-follows-one-clock
      (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midseq-the-predivision-sites-hold-the-denominator
 (implies (and (natp i) (< i 16)) (member-equal (ts-midseq-pc-at base i) *ts-midseq-multiply-sites*))
 :hints (("Goal" :cases ((< i 8) (equal base 6) (equal base 63)) :in-theory (enable ts-midseq-pc-at)))))
(local (defthmd ts-midseq-one-clock-keeps-the-denominator
 (implies (and (natp i) (< i 16) (ts-midseq-prefix-p 18 base pins prior)
      (unsigned-byte-p 48 (ts-mp-at i (ts-mp-den t nil))))
  (equal (ts-mp-at (1+ i) (ts-mp-den t nil)) (ts-mp-at i (ts-mp-den t nil))))
 :hints (("Goal" :use ((:instance ts-midseq-prefix-clock (n 18)) ts-midseq-the-predivision-sites-hold-the-denominator
    ts-midseq-following-environment
    (:instance ts-midseq-the-physical-denominator-is-held-on-every-gain-and-scaling-clock
     (pc (ts-midseq-pc-at base i)) (age (ts-mp-age-at i)) (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-mp-env-at (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midseq-the-denominator-at-row-entry-is-retained-through-both-normalization-multiplications
 (implies (and (natp n) (<= n 16) (ts-midseq-prefix-p 18 base pins prior) (unsigned-byte-p 48 (ts-mp-at 0 (ts-mp-den t nil))))
    (equal (ts-mp-at n (ts-mp-den t nil)) (ts-mp-at 0 (ts-mp-den t nil))))
 :hints (("Goal" :induct (ts-midseq-count n)
     :in-theory (union-theories '((:induction ts-midseq-count) natp zp (:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
     :do-not '(preprocess generalize eliminate-destructors))
     ("Subgoal *1/2" :use ((:instance ts-midseq-one-clock-keeps-the-denominator (i (1- n))))
      :in-theory (union-theories '(natp zp fix-of-number unicity-of-0 acl2::fold-consts-in-+
         (:e binary-+) (:e <) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)))))


(local (defthmd ts-midseq-the-two-reads-give-the-reference-numerical-issue
 (let* ((read (nth 0 pins)) (hold (nth 1 pins)) (issue (ts-mp-env-at 2 pins prior)) (rom (acl2::stories260k-fixed-rom)))
  (implies (and (ts-layer-gain-fetch-p base ell row read hold prior) (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-factor-data-p 94 issue)
         (equal (ts-mp-gained-value pins prior)
           (* (acl2::tp-read (list :x row) ram rom tape) (acl2::tp-read (ts-layer-gain-address base ell row) ram rom tape))))))
 :hints (("Goal" :use ((:instance ts-midram-the-same-two-read-clocks-bring-the-addressed-activation-and-trained-coefficient-to-issue
     (pc base) (read (nth 0 pins)) (hold (nth 1 pins)) (q (nth 2 pins)))
     (:instance ts-ref-x-ram-agrees-p-necc (probe row)))
    :in-theory (union-theories '(ts-layer-gain-fetch-p ts-layer-gain-coordinate-p ts-mp-gained-value
       ts-factor-data-p ts-mp-env-at ts-mp-state-at ts-factor-rising-env (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midseq-the-layer-divider-receives-the-scaled-trained-product-and-the-original-denominator
 (let* ((rom (acl2::stories260k-fixed-rom)) (x (acl2::tp-read (list :x row) ram rom tape))
        (gain (acl2::tp-read (ts-layer-gain-address base ell row) ram rom tape))
        (den (ts-mp-at 0 (ts-mp-den t nil))))
  (implies (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior) (ts-ref-x-ram-agrees-p prior ram tape)
            (ts-midseq-row-prefix-p base pins prior) (unsigned-byte-p 48 den))
     (and (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (* x gain) 512)))
          (equal (ts-mp-at 18 (ts-div-source :den)) den))))
 :hints (("Goal" :use (ts-midseq-the-two-reads-give-the-reference-numerical-issue
     ts-midseq-the-physical-divide-issues-the-gain-weighted-activation-times-512
     ts-midseq-the-physical-divide-issues-the-preceding-denominator-register
     (:instance ts-midseq-the-denominator-at-row-entry-is-retained-through-both-normalization-multiplications (n 16)))
   :in-theory (union-theories '(ts-midseq-row-prefix-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
