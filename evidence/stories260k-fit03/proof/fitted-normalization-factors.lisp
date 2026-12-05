; Follow each normalization row from the signed activation and gain through division to the physical activation RAM.
(in-package "SV")
(include-book "fitted-normalization-multipliers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the remaining clocks for the accumulator, the distributed sum, the scalar writeback and the operand registers.
(defun ts-mp-mac-bits (left next)
 (if (zp left) nil
    (let* ((bit (- 64 left)) (shared (member-equal bit '(32 33 38)))
           (word (if shared (ts-launch-word 7 "mac_value" next) (ts-norm-a "mac_value_0" next))))
     (cons (svex-call 'partsel (list (if shared (- bit 32) bit) 1 word)) (ts-mp-mac-bits (1- left) next)))))
(defun ts-mp-mac (next) (svex-rewrite-top (ts-row-pack-bits (ts-mp-mac-bits 64 next))))
(defun ts-mp-den (current next) (ts-launch-word 48 (if current '("core" . "den_q") '("core" . "den_operand")) next))
(defun ts-mp-source (kind)
 (case kind (:fetch (ts-norm-a "a_q" nil)) (:fetch-den (ts-mp-den t nil))
   (:hold-a (ts-div-source :a)) (:hold-den (ts-mp-den nil nil)) (:hold-acc (ts-norm-a "accumulator" nil))
   (:add (ts-norm-a "product" nil)) ((:hold-mac :store) (ts-mp-mac nil)) (otherwise 0)))
(defun ts-mp-actual (kind)
 (case kind ((:fetch :hold-a) (ts-norm-a "a_operand" t)) ((:fetch-den :hold-den) (ts-mp-den nil t))
   ((:clear-acc :hold-acc) (ts-norm-a "accumulator" t)) ((:add :hold-mac) (ts-mp-mac t))
   (:store (ts-norm-a "a_q" t)) (otherwise 0)))
(defun ts-mp-gate (pc age kind)
 (m5d-vg-all (list (ts-factor-cursor pc age)
   (if (eq kind :clear-acc) 1 (ts-head-clock-sized (if (member-equal kind '(:fetch-den :hold-den)) 48 64) (ts-mp-source kind)))
   (if (eq kind :add) (m5d-vg-test '=== (ts-norm-a "accumulator" nil) 0) 1))))
(defun ts-mp-output (pc age kind actual)
 (ts-qd-selected (ts-mp-gate pc age kind) (if actual (ts-mp-actual kind) (ts-mp-source kind))))
(ts-factor-compare (ts-mp-output 94 2 :clear-acc t) (ts-mp-output 94 2 :clear-acc nil) ts-mp-94-2-clear-acc)
(ts-factor-compare (ts-mp-output 94 3 :hold-acc t) (ts-mp-output 94 3 :hold-acc nil) ts-mp-94-3-hold-acc)
(ts-factor-compare (ts-mp-output 94 4 :add t) (ts-mp-output 94 4 :add nil) ts-mp-94-4-add)
(ts-factor-compare (ts-mp-output 94 5 :hold-mac t) (ts-mp-output 94 5 :hold-mac nil) ts-mp-94-5-hold-mac)
(ts-factor-compare (ts-mp-output 94 6 :hold-mac t) (ts-mp-output 94 6 :hold-mac nil) ts-mp-94-6-hold-mac)
(ts-factor-compare (ts-mp-output 94 7 :store t) (ts-mp-output 94 7 :store nil) ts-mp-94-7-store)
(ts-factor-compare (ts-mp-output 95 0 :fetch t) (ts-mp-output 95 0 :fetch nil) ts-mp-95-0-fetch)
(ts-factor-compare (ts-mp-output 95 1 :hold-a t) (ts-mp-output 95 1 :hold-a nil) ts-mp-95-1-hold-a)
(ts-factor-compare (ts-mp-output 95 2 :clear-acc t) (ts-mp-output 95 2 :clear-acc nil) ts-mp-95-2-clear-acc)
(ts-factor-compare (ts-mp-output 95 3 :hold-acc t) (ts-mp-output 95 3 :hold-acc nil) ts-mp-95-3-hold-acc)
(ts-factor-compare (ts-mp-output 95 4 :add t) (ts-mp-output 95 4 :add nil) ts-mp-95-4-add)
(ts-factor-compare (ts-mp-output 95 5 :hold-mac t) (ts-mp-output 95 5 :hold-mac nil) ts-mp-95-5-hold-mac)
(ts-factor-compare (ts-mp-output 95 6 :hold-mac t) (ts-mp-output 95 6 :hold-mac nil) ts-mp-95-6-hold-mac)
(ts-factor-compare (ts-mp-output 95 7 :store t) (ts-mp-output 95 7 :store nil) ts-mp-95-7-store)
(ts-factor-compare (ts-mp-output 96 0 :fetch t) (ts-mp-output 96 0 :fetch nil) ts-mp-96-0-fetch)
(ts-factor-compare (ts-mp-output 96 1 :hold-a t) (ts-mp-output 96 1 :hold-a nil) ts-mp-96-1-hold-a)
(ts-factor-compare (ts-mp-output 96 0 :fetch-den t) (ts-mp-output 96 0 :fetch-den nil) ts-mp-96-0-fetch-den)
(ts-factor-compare (ts-mp-output 96 1 :hold-den t) (ts-mp-output 96 1 :hold-den nil) ts-mp-96-1-hold-den)

; Follow each retained physical register through one actual rising edge.
(defthmd ts-mp-register-after-a-clock
 (implies (and (member-equal name '(("core" . "a_operand") ("core" . "den_operand") ("core" . "a_q")
               ("core" . "product") ("core" . "accumulator") ("core" . "mac_value_0") "mac_value"))
               (natp width) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
    :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
         ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
         svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
         (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
         (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defun ts-mp-count-down (n)
 (if (zp n) 0 (1+ (ts-mp-count-down (1- n))))))
(local (defthmd ts-mp-one-result-bit
 (implies (integerp pos)
    (equal (svex-eval (svex-call 'partsel (list pos 1 form)) env)
           (4vec-part-select pos 1 (svex-eval form env))))
 :hints (("Goal" :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                     4veclist-fix 4veclist-nth-safe-of-cons ts-row-eval-of-integer
                     4vec-fix-of-4vec 4vec-p-when-integerp return-type-of-svex-eval.val
                     car-cons cdr-cons (:e 4vec-fix) (:e zp) (:e consp) (:e fnsym-fix)
                     (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-mp-assembled-mac-bits-after-a-clock
 (implies (and (bitp rst) (bitp rx))
 (equal (svex-eval (ts-row-pack-bits (ts-mp-mac-bits n nil))
                (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
        (svex-eval (ts-row-pack-bits (ts-mp-mac-bits n t)) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :induct (ts-mp-count-down n)
     :in-theory (union-theories '((:induction ts-mp-count-down) ts-mp-mac-bits ts-norm-a ts-row-pack-bits
             ts-row-eval-constant-width-concat ts-mp-one-result-bit zp natp ts-mp-register-after-a-clock
             ts-row-eval-of-integer (:e integerp) (:e natp) (:e member-equal) endp car-cons cdr-cons
             (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e zp)) (theory 'minimal-theory)))))
(defthmd ts-mp-observe-the-complete-mac-after-a-clock
 (implies (and (bitp rst) (bitp rx))
    (equal (svex-eval (ts-mp-mac nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
           (svex-eval (ts-mp-mac t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-mac ts-mp-assembled-mac-bits-after-a-clock svex-rewrite-top-correct)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Use the cursor and the source width to discharge the checked gate at each operation.
(local (defthmd ts-mp-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-mp-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-mp-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-mp-known-equality m5d-vg-all ts-mp-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-mp-kind-known-p (kind env)
 (and (or (eq kind :clear-acc) (unsigned-byte-p (if (member-equal kind '(:fetch-den :hold-den)) 48 64) (svex-eval (ts-mp-source kind) env)))
      (or (not (eq kind :add)) (equal (svex-eval (ts-norm-a "accumulator" nil) env) 0))))
(local (defthmd ts-mp-legal-clock-enables-the-write
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env) (ts-mp-kind-known-p kind env))
     (equal (svex-eval (ts-mp-gate pc age kind) env) 1))
 :hints (("Goal" :cases ((eq kind :add) (eq kind :clear-acc))
  :in-theory (union-theories '(ts-mp-gate ts-mp-kind-known-p ts-mp-cursor-value ts-mp-known-equality ts-product-clock-defined-size-makes-the-test-true
     m5d-vg-all ts-mp-eval-bitand ts-row-eval-of-integer (:e integerp) (:e member-equal) (:e natp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr)
     (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-mp-field (kind)
 (case kind ((:fetch :hold-a) (ts-div-source :a)) ((:fetch-den :hold-den) (ts-mp-den nil nil))
     ((:clear-acc :hold-acc) (ts-norm-a "accumulator" nil)) ((:add :hold-mac) (ts-mp-mac nil))
     (:store (ts-norm-a "a_q" nil)) (otherwise 0)))
(local (defthmd ts-mp-observe-register-in-the-following-pin-environment
 (implies (and (member-equal name '(("core" . "a_operand") ("core" . "den_operand") ("core" . "a_q")
               ("core" . "product") ("core" . "accumulator") ("core" . "mac_value_0") "mac_value"))
               (natp width) (ts-qn-bits-p p))
  (equal (svex-eval (ts-launch-word width name nil) (ts-factor-rising-env p q prior))
         (svex-eval (ts-launch-word width name t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-register-after-a-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-observe-mac-in-the-following-pin-environment
 (implies (ts-qn-bits-p p) (equal (svex-eval (ts-mp-mac nil) (ts-factor-rising-env p q prior))
                                (svex-eval (ts-mp-mac t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-the-complete-mac-after-a-clock (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-factor-rising-env ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-next-env-reads-the-clocked-value
 (implies (ts-qn-bits-p p)
    (equal (svex-eval (ts-mp-field kind) (ts-factor-rising-env p q prior)) (svex-eval (ts-mp-actual kind) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-field ts-mp-actual ts-norm-a ts-mp-den ts-div-source
     ts-mp-observe-register-in-the-following-pin-environment ts-mp-observe-mac-in-the-following-pin-environment ts-row-eval-of-integer
     member-equal (:e member-equal) (:e natp) (:e integerp) (:e consp) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-mp-edge (pc age kind lemma name)
 `(defthmd ,name
    (let ((env (ts-qn-env p prior)))
    (implies (and (ts-qn-bits-p p) (ts-factor-clock-p ,pc ,age env) (ts-mp-kind-known-p ,kind env))
       (equal (svex-eval (ts-mp-field ,kind) (ts-factor-rising-env p q prior)) (svex-eval (ts-mp-source ,kind) env))))
    :hints (("Goal" :use ((:instance ,lemma (env (ts-qn-env p prior)))
              (:instance ts-mp-legal-clock-enables-the-write (pc ,pc) (age ,age) (kind ,kind) (env (ts-qn-env p prior)))
              (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-mp-gate ,pc ,age ,kind)) (rhs (ts-mp-source ,kind)))
              (:instance ts-probability-true-guard-selects-the-expression (env (ts-qn-env p prior)) (en (ts-mp-gate ,pc ,age ,kind)) (rhs (ts-mp-actual ,kind))))
       :in-theory (union-theories '(ts-mp-next-env-reads-the-clocked-value ts-mp-output ts-qd-selected (:e natp) (:e equal)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))
(ts-mp-edge 94 2 :clear-acc ts-mp-94-2-clear-acc ts-mp-clock-94-2-clear-acc)
(ts-mp-edge 94 3 :hold-acc ts-mp-94-3-hold-acc ts-mp-clock-94-3-hold-acc)
(ts-mp-edge 94 4 :add ts-mp-94-4-add ts-mp-clock-94-4-add)
(ts-mp-edge 94 5 :hold-mac ts-mp-94-5-hold-mac ts-mp-clock-94-5-hold-mac)
(ts-mp-edge 94 6 :hold-mac ts-mp-94-6-hold-mac ts-mp-clock-94-6-hold-mac)
(ts-mp-edge 94 7 :store ts-mp-94-7-store ts-mp-clock-94-7-store)
(ts-mp-edge 95 0 :fetch ts-mp-95-0-fetch ts-mp-clock-95-0-fetch)
(ts-mp-edge 95 1 :hold-a ts-mp-95-1-hold-a ts-mp-clock-95-1-hold-a)
(ts-mp-edge 95 2 :clear-acc ts-mp-95-2-clear-acc ts-mp-clock-95-2-clear-acc)
(ts-mp-edge 95 3 :hold-acc ts-mp-95-3-hold-acc ts-mp-clock-95-3-hold-acc)
(ts-mp-edge 95 4 :add ts-mp-95-4-add ts-mp-clock-95-4-add)
(ts-mp-edge 95 5 :hold-mac ts-mp-95-5-hold-mac ts-mp-clock-95-5-hold-mac)
(ts-mp-edge 95 6 :hold-mac ts-mp-95-6-hold-mac ts-mp-clock-95-6-hold-mac)
(ts-mp-edge 95 7 :store ts-mp-95-7-store ts-mp-clock-95-7-store)
(ts-mp-edge 96 0 :fetch ts-mp-96-0-fetch ts-mp-clock-96-0-fetch)
(ts-mp-edge 96 1 :hold-a ts-mp-96-1-hold-a ts-mp-clock-96-1-hold-a)
(ts-mp-edge 96 0 :fetch-den ts-mp-96-0-fetch-den ts-mp-clock-96-0-fetch-den)
(ts-mp-edge 96 1 :hold-den ts-mp-96-1-hold-den ts-mp-clock-96-1-hold-den)

; Index the 18 physical clocks from row entry to the division issue.
(defun ts-mp-state-at (n pins prior)
 (if (zp n) prior (ts-row-state-after (ts-mp-state-at (1- n) pins prior) (nth (1- n) pins))))
(defun ts-mp-env-at (n pins prior) (ts-qn-env (nth n pins) (ts-mp-state-at n pins prior)))
(defun ts-mp-pc-at (i) (cond ((< i 8) 94) ((< i 16) 95) (t 96)))
(defun ts-mp-age-at (i) (cond ((< i 8) i) ((< i 16) (- i 8)) (t (- i 16))))
(defun ts-mp-prefix-p (n pins prior)
 (if (zp n) t (let ((i (1- n)))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-mp-pc-at i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))
        (ts-mp-prefix-p i pins prior)))))
(local (defun ts-mp-count (n) (if (zp n) 0 (1+ (ts-mp-count (1- n))))))
(local (defthmd ts-mp-prefix-clock
 (implies (and (natp n) (natp i) (< i n) (ts-mp-prefix-p n pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-mp-pc-at i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-mp-count n) :in-theory (union-theories '((:induction ts-mp-count) ts-mp-prefix-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-mp-following-environment
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-mp-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-edge-between-named-clocks
 (implies (and (natp i) (ts-qn-bits-p (nth i pins))
      (member-equal name '(("core" . "a_operand") ("core" . "den_operand") ("core" . "a_q")
               ("core" . "product") ("core" . "accumulator") ("core" . "mac_value_0") "mac_value")) (natp width))
    (equal (svex-eval (ts-launch-word width name nil) (ts-mp-env-at (1+ i) pins prior))
           (svex-eval (ts-launch-word width name t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-mp-observe-register-in-the-following-pin-environment
         (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))) ts-mp-following-environment)
    :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-mp-index-edge (slot kind edge name)
 `(local (defthmd ,name
    (implies (and (ts-mp-prefix-p 18 pins prior) (ts-mp-kind-known-p ,kind (ts-mp-env-at ,slot pins prior)))
       (equal (svex-eval (ts-mp-field ,kind) (ts-mp-env-at ,(1+ slot) pins prior)) (svex-eval (ts-mp-source ,kind) (ts-mp-env-at ,slot pins prior))))
   :hints (("Goal" :use ((:instance ,edge (p (nth ,slot pins)) (q (nth ,(1+ slot) pins)) (prior (ts-mp-state-at ,slot pins prior)))
                               (:instance ts-mp-prefix-clock (n 18) (i ,slot)) (:instance ts-mp-following-environment (i ,slot)))
       :in-theory (union-theories '(ts-mp-env-at (:e ts-mp-pc-at) (:e ts-mp-age-at) (:e binary-+) (:e natp) (:e <) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-mp-index-edge 2 :clear-acc ts-mp-clock-94-2-clear-acc ts-mp-slot-2-clear-acc)
(ts-mp-index-edge 3 :hold-acc ts-mp-clock-94-3-hold-acc ts-mp-slot-3-hold-acc)
(ts-mp-index-edge 4 :add ts-mp-clock-94-4-add ts-mp-slot-4-add)
(ts-mp-index-edge 5 :hold-mac ts-mp-clock-94-5-hold-mac ts-mp-slot-5-hold-mac)
(ts-mp-index-edge 6 :hold-mac ts-mp-clock-94-6-hold-mac ts-mp-slot-6-hold-mac)
(ts-mp-index-edge 7 :store ts-mp-clock-94-7-store ts-mp-slot-7-store)
(ts-mp-index-edge 8 :fetch ts-mp-clock-95-0-fetch ts-mp-slot-8-fetch)
(ts-mp-index-edge 9 :hold-a ts-mp-clock-95-1-hold-a ts-mp-slot-9-hold-a)
(ts-mp-index-edge 10 :clear-acc ts-mp-clock-95-2-clear-acc ts-mp-slot-10-clear-acc)
(ts-mp-index-edge 11 :hold-acc ts-mp-clock-95-3-hold-acc ts-mp-slot-11-hold-acc)
(ts-mp-index-edge 12 :add ts-mp-clock-95-4-add ts-mp-slot-12-add)
(ts-mp-index-edge 13 :hold-mac ts-mp-clock-95-5-hold-mac ts-mp-slot-13-hold-mac)
(ts-mp-index-edge 14 :hold-mac ts-mp-clock-95-6-hold-mac ts-mp-slot-14-hold-mac)
(ts-mp-index-edge 15 :store ts-mp-clock-95-7-store ts-mp-slot-15-store)
(ts-mp-index-edge 16 :fetch ts-mp-clock-96-0-fetch ts-mp-slot-16-fetch)
(ts-mp-index-edge 17 :hold-a ts-mp-clock-96-1-hold-a ts-mp-slot-17-hold-a)
(ts-mp-index-edge 16 :fetch-den ts-mp-clock-96-0-fetch-den ts-mp-slot-16-fetch-den)
(ts-mp-index-edge 17 :hold-den ts-mp-clock-96-1-hold-den ts-mp-slot-17-hold-den)

; Follow each product through its writeback and the next operand fetch.
(defmacro ts-mp-at (n word) `(svex-eval ,word (ts-mp-env-at ,n pins prior)))
(defun ts-mp-product-word (pc env)
 (loghead 64 (* (logext 47 (ts-factor-x-value pc env)) (logext 33 (ts-factor-y-value pc env)))))
(local (defthmd ts-mp-product-at-4
 (implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
   (equal (ts-mp-at 4 (ts-norm-a "product" nil)) (ts-mp-product-word 94 (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :use ((:instance ts-factor-two-physical-clocks-capture-and-multiply-the-issued-factors
         (pc 94) (p (nth 2 pins)) (q (nth 3 pins)) (prior (ts-mp-state-at 2 pins prior)))
         (:instance ts-mp-following-environment (i 2))
         (:instance ts-mp-prefix-clock (i 2) (n 18)) (:instance ts-mp-prefix-clock (i 3) (n 18))
         (:instance ts-mp-edge-between-named-clocks (i 3) (name '("core" . "product")) (width 64)))
  :in-theory (union-theories '(ts-norm-a ts-mp-product-word ts-mp-env-at (:e ts-mp-pc-at) (:e ts-mp-age-at)
        (:e member-equal) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-retirement-at-8
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 64 (ts-mp-at 4 (ts-norm-a "product" nil))))
     (equal (ts-mp-at 8 (ts-norm-a "a_q" nil)) (ts-mp-at 4 (ts-norm-a "product" nil))))
 :hints (("Goal" :use (ts-mp-slot-2-clear-acc ts-mp-slot-3-hold-acc ts-mp-slot-4-add
                       ts-mp-slot-5-hold-mac ts-mp-slot-6-hold-mac ts-mp-slot-7-store)
       :in-theory (union-theories '(ts-mp-kind-known-p ts-mp-field ts-mp-source ts-row-eval-of-integer (:e member-equal) (:e integerp) (:e equal)
           (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-product-at-12
 (implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior)))
   (equal (ts-mp-at 12 (ts-norm-a "product" nil)) (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior))))
 :hints (("Goal" :use ((:instance ts-factor-two-physical-clocks-capture-and-multiply-the-issued-factors
         (pc 95) (p (nth 10 pins)) (q (nth 11 pins)) (prior (ts-mp-state-at 10 pins prior)))
         (:instance ts-mp-following-environment (i 10))
         (:instance ts-mp-prefix-clock (i 10) (n 18)) (:instance ts-mp-prefix-clock (i 11) (n 18))
         (:instance ts-mp-edge-between-named-clocks (i 11) (name '("core" . "product")) (width 64)))
  :in-theory (union-theories '(ts-norm-a ts-mp-product-word ts-mp-env-at (:e ts-mp-pc-at) (:e ts-mp-age-at)
        (:e member-equal) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-retirement-at-16
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 64 (ts-mp-at 12 (ts-norm-a "product" nil))))
     (equal (ts-mp-at 16 (ts-norm-a "a_q" nil)) (ts-mp-at 12 (ts-norm-a "product" nil))))
 :hints (("Goal" :use (ts-mp-slot-10-clear-acc ts-mp-slot-11-hold-acc ts-mp-slot-12-add
                       ts-mp-slot-13-hold-mac ts-mp-slot-14-hold-mac ts-mp-slot-15-store)
       :in-theory (union-theories '(ts-mp-kind-known-p ts-mp-field ts-mp-source ts-row-eval-of-integer (:e member-equal) (:e integerp) (:e equal)
           (:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-fetch-at-8
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 64 (ts-mp-at 8 (ts-norm-a "a_q" nil))))
    (equal (ts-mp-at 10 (ts-div-source :a)) (ts-mp-at 8 (ts-norm-a "a_q" nil))))
 :hints (("Goal" :use (ts-mp-slot-8-fetch ts-mp-slot-9-hold-a)
   :in-theory (union-theories '(ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-fetch-at-16
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 64 (ts-mp-at 16 (ts-norm-a "a_q" nil))))
    (equal (ts-mp-at 18 (ts-div-source :a)) (ts-mp-at 16 (ts-norm-a "a_q" nil))))
 :hints (("Goal" :use (ts-mp-slot-16-fetch ts-mp-slot-17-hold-a)
   :in-theory (union-theories '(ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-fetch-den-at-16
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 48 (ts-mp-at 16 (ts-mp-den t nil))))
    (equal (ts-mp-at 18 (ts-mp-den nil nil)) (ts-mp-at 16 (ts-mp-den t nil))))
 :hints (("Goal" :use (ts-mp-slot-16-fetch-den ts-mp-slot-17-hold-den)
   :in-theory (union-theories '(ts-mp-kind-known-p ts-mp-field ts-mp-source (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

; Use signed widths to show the activation, weight and scale fit the divider numerator exactly.
(local (defthmd ts-mp-the-gained-activation-fits
 (implies (and (signed-byte-p 16 a) (signed-byte-p 10 b)) (signed-byte-p 26 (* a b)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))
(local (fgl::def-fgl-thm ts-mp-sized-extensions
 (and (equal (logext 47 (logext 16 a)) (logext 16 a))
      (equal (logext 33 (logext 10 b)) (logext 10 b))
      (equal (logext 47 (loghead 64 (logext 26 w))) (logext 26 w))) :rule-classes nil))
(local (defthm ts-mp-operand-extensions
 (and (equal (logext 47 (logext 16 a)) (logext 16 a)) (equal (logext 33 (logext 10 b)) (logext 10 b))
      (implies (signed-byte-p 26 w) (equal (logext 47 (loghead 64 w)) w)))
 :hints (("Goal" :use (ts-mp-sized-extensions) :in-theory (union-theories '(acl2::logext-identity (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)) :rule-classes nil))
(defun ts-mp-gained-value (pins prior)
 (let ((env (ts-mp-env-at 2 pins prior)))
   (* (logext 16 (svex-eval (ts-factor-x) env)) (logext 10 (svex-eval (ts-head-arithmetic-field :weight) env)))))
(local (defthmd ts-mp-gain-product-and-size
 (and (equal (ts-mp-product-word 94 (ts-mp-env-at 2 pins prior)) (loghead 64 (ts-mp-gained-value pins prior)))
      (signed-byte-p 26 (ts-mp-gained-value pins prior)))
 :hints (("Goal" :use ((:instance ts-mp-operand-extensions
       (a (svex-eval (ts-factor-x) (ts-mp-env-at 2 pins prior))) (b (svex-eval (ts-head-arithmetic-field :weight) (ts-mp-env-at 2 pins prior))) (w 0)))
  :in-theory (union-theories '(ts-mp-product-word ts-factor-x-value ts-factor-y-value ts-mp-gained-value ts-mp-the-gained-activation-fits
     bitops::signed-byte-p-of-logext (:e nfix) (:e posp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-first-multiply-reaches-the-scaling-input
 (implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
   (equal (ts-mp-at 10 (ts-div-source :a)) (loghead 64 (ts-mp-gained-value pins prior))))
 :hints (("Goal" :use (ts-mp-product-at-4 ts-mp-retirement-at-8 ts-mp-fetch-at-8)
     :in-theory (union-theories '(ts-mp-gain-product-and-size bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-scaling-product
 (implies (equal (ts-mp-at 10 (ts-div-source :a)) (loghead 64 (ts-mp-gained-value pins prior)))
   (and (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior))
        (equal (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior)) (loghead 64 (* (ts-mp-gained-value pins prior) 512)))))
 :hints (("Goal" :use (ts-mp-gain-product-and-size (:instance ts-mp-operand-extensions (a 0) (b 0) (w (ts-mp-gained-value pins prior))))
   :in-theory (union-theories '(ts-factor-data-p ts-mp-product-word ts-factor-x-value ts-factor-y-value bitops::unsigned-byte-p-of-loghead
      (:e logext) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-sized-product
 (unsigned-byte-p 64 (ts-mp-product-word pc env))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-product-word bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-mp-product-and-retirement-of-scaling
 (implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 95 (ts-mp-env-at 10 pins prior)))
   (and (equal (ts-mp-at 16 (ts-norm-a "a_q" nil)) (ts-mp-product-word 95 (ts-mp-env-at 10 pins prior)))
        (unsigned-byte-p 64 (ts-mp-at 16 (ts-norm-a "a_q" nil)))))
 :hints (("Goal" :use (ts-mp-retirement-at-16) :in-theory (union-theories '(ts-mp-product-at-12 ts-mp-sized-product)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mp-the-physical-divide-issues-the-gain-weighted-activation-times-512
 (implies (and (ts-mp-prefix-p 18 pins prior) (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)))
    (equal (ts-mp-at 18 (ts-div-source :a)) (loghead 64 (* (ts-mp-gained-value pins prior) 512))))
 :hints (("Goal" :use (ts-mp-first-multiply-reaches-the-scaling-input ts-mp-scaling-product ts-mp-product-and-retirement-of-scaling ts-mp-fetch-at-16)
  :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-mp-the-physical-divide-issues-the-preceding-denominator-register
 (implies (and (ts-mp-prefix-p 18 pins prior) (unsigned-byte-p 48 (ts-mp-at 16 (ts-mp-den t nil))))
    (equal (ts-mp-at 18 (ts-div-source :den)) (ts-mp-at 16 (ts-mp-den t nil))))
 :hints (("Goal" :use (ts-mp-fetch-den-at-16) :in-theory (union-theories '(ts-mp-den ts-div-source (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

; Derive clock qualifications from the single row entry and the uninterrupted fitted history.
(local (defthmd ts-mp-cursor-from-its-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e equal) (:e binary-+) (:e zp) (:e car) (:e cdr) (:e consp) (:e endp))
                                (theory 'minimal-theory))))))
(local (defthmd ts-mp-alignment-makes-the-multiplier-clock-eligible
 (let ((env (ts-qn-env pin prior)))
 (implies (and (natp i) (< i 18) (ts-nw-aligned-p i row pos pin prior) (equal (svex-eval (ts-control-cancel-form) env) 0))
          (ts-factor-clock-p (ts-mp-pc-at i) (ts-mp-age-at i) env)))
 :hints (("Goal" :use ((:instance ts-mp-cursor-from-its-fields (env (ts-qn-env pin prior))))
    :in-theory (union-theories '(ts-nw-aligned-p ts-frame-stop-state ts-frame-coordinate ts-factor-clock-p ts-mp-pc-at ts-mp-age-at
      nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e <) (:e binary-+) (:e zp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-tail-at-next-clock
 (implies (natp i) (equal (nthcdr (1+ i) pins) (cdr (nthcdr i pins))))
 :hints (("Goal" :use ((:instance acl2::nthcdr-of-nthcdr (a 1) (b i) (x pins)))
  :in-theory (union-theories '(natp nfix nthcdr (:e nfix) (:e zp) (:e binary-+) cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-contacts-here-and-at-the-next-clock
 (implies (and (natp i) (< i (len pins)) (ts-run-contacts-p (nthcdr i pins) (ts-mp-state-at i pins prior)))
   (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)
        (ts-engine-ready-p (ts-mp-env-at i pins prior)) (ts-run-contacts-p (nthcdr (1+ i) pins) (ts-mp-state-at (1+ i) pins prior))))
 :hints (("Goal" :expand ((ts-run-contacts-p (nthcdr i pins) (ts-mp-state-at i pins prior)) (ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-tail-at-next-clock ts-mp-next-index-arithmetic ts-mp-env-at ts-qn-env ts-qn-bits-p
        acl2::car-of-nthcdr acl2::consp-of-nthcdr endp zp natp nfix (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-step-at-the-next-index
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior) (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
     :in-theory (union-theories '(ts-mp-next-index-arithmetic natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-one-reached-index
 (implies (and (natp i) (< i 18) (< i (len pins)) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
      (ts-nw-aligned-p i row pos (nth i pins) (ts-mp-state-at i pins prior))
      (ts-run-contacts-p (nthcdr i pins) (ts-mp-state-at i pins prior)))
   (and (ts-nw-aligned-p (1+ i) row pos (nth (1+ i) pins) (ts-mp-state-at (1+ i) pins prior))
        (ts-run-contacts-p (nthcdr (1+ i) pins) (ts-mp-state-at (1+ i) pins prior))
        (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-mp-pc-at i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-mp-contacts-here-and-at-the-next-clock
          (:instance ts-mp-alignment-makes-the-multiplier-clock-eligible (pin (nth i pins)) (prior (ts-mp-state-at i pins prior)))
          (:instance ts-nw-one-real-clock-advances-the-row-and-divider-together (slot i) (pin (nth i pins)) (future (nth (1+ i) pins))
                       (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-mp-step-at-the-next-index ts-mp-env-at ts-frame-slot-p natp unsigned-byte-p integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

; Identify the indexed state with replay of the first 18 physical inputs.
(local (defthmd ts-mp-first-pin (equal (nth 0 pins) (car pins)) :hints (("Goal" :in-theory (enable nth)))))
(local (defthmd ts-mp-previous-index
 (implies (posp n) (and (natp (1- n)) (equal (1+ (1- n)) n) (integerp (1- n)) (< (1- n) n)))))
(defthmd ts-mp-the-reached-normalization-row-establishes-its-first-eighteen-clock-conditions
 (implies (and (natp n) (<= n 18) (<= n (len pins)) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (ts-run-contacts-p pins prior) (ts-nw-aligned-p 0 row pos (car pins) prior))
    (and (ts-mp-prefix-p n pins prior) (ts-run-contacts-p (nthcdr n pins) (ts-mp-state-at n pins prior))
         (ts-nw-aligned-p n row pos (nth n pins) (ts-mp-state-at n pins prior))))
 :hints (("Goal" :induct (ts-mp-count n) :in-theory (union-theories '((:induction ts-mp-count) zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-mp-one-reached-index (i (1- n))) ts-mp-previous-index)
       :expand ((ts-mp-prefix-p n pins prior))
       :in-theory (union-theories '(ts-mp-previous-index natp posp zp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :expand ((ts-mp-prefix-p 0 pins prior) (ts-mp-state-at 0 pins prior))
       :in-theory (union-theories '(zp natp acl2::nthcdr-when-zp ts-mp-first-pin endp (:e zp) (:e equal) (:e integerp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-mp-state-at-a-nonempty-prefix
 (implies (natp n) (equal (ts-mp-state-at (1+ n) (cons p pins) prior) (ts-mp-state-at n pins (ts-row-state-after prior p))))
 :hints (("Goal" :induct (ts-mp-count n) :in-theory (union-theories '((:induction ts-mp-count) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :expand ((ts-mp-state-at (1+ n) (cons p pins) prior) (:free (st) (ts-mp-state-at n pins st)) (nth n (cons p pins)))
       :use ((:instance ts-mp-next-index-arithmetic (i n)) ts-mp-previous-index) :in-theory (union-theories '(zp natp posp car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :expand ((ts-mp-state-at 1 (cons p pins) prior) (:free (st in) (ts-mp-state-at 0 in st)))
       :in-theory (union-theories '(zp natp nth endp car-cons cdr-cons (:e equal) (:e binary-+) (:e zp) (:e integerp) (:e <) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-mp-state-at-the-end-of-an-appended-prefix
 (equal (ts-mp-state-at (len front) (append front tail) prior) (ts-row-replay front prior))
 :hints (("Goal" :induct (ts-row-replay front prior)
   :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay len binary-append ts-mp-state-at-a-nonempty-prefix (:t len) natp
         endp (:e zp) (:e equal) (:e natp) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((:free (in) (ts-mp-state-at 0 in prior))) :in-theory (union-theories '(ts-row-replay len endp (:e zp) (:e equal)) (theory 'minimal-theory))))))

; Connect the reconstructed operands to rounded division, saturation and the selected RAM column.
(local (defthmd ts-mp-first-after-front
 (equal (nth (len front) (append front tail)) (car tail))
 :hints (("Goal" :induct (len front) :in-theory (enable len nth binary-append)))))
(local (defthmd ts-mp-issue-at-index-18
 (implies (ts-nw-layout-p parts) (equal (ts-mp-env-at 18 (ts-nw-prep parts) prior) (ts-nw-issue-env parts prior)))
 :hints (("Goal" :use ((:instance ts-mp-state-at-the-end-of-an-appended-prefix (front (car parts)) (tail (ts-nw-window parts)))
                       (:instance ts-mp-first-after-front (front (car parts)) (tail (ts-nw-window parts))))
  :in-theory (union-theories '(ts-nw-layout-p ts-mp-env-at ts-nw-prep ts-nw-issue-env ts-nw-window ts-qn-window-pins car-cons cdr-cons (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-mp-denominator (parts prior) (svex-eval (ts-mp-den t nil) (ts-mp-env-at 16 (ts-nw-prep parts) prior)))
(defun ts-mp-scaled-activation (parts prior) (* (ts-mp-gained-value (ts-nw-prep parts) prior) 512))
(local (defthmd ts-mp-scaled-value-fits
 (implies (signed-byte-p 26 w) (signed-byte-p 64 (* w 512)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))
(local (fgl::def-fgl-thm ts-mp-signed-64-after-its-own-word (equal (logext 64 (loghead 64 v)) (logext 64 v)) :rule-classes nil))
(local (defthmd ts-mp-scaling-is-exact-in-the-signed-64-bit-word
 (equal (logext 64 (loghead 64 (ts-mp-scaled-activation parts prior))) (ts-mp-scaled-activation parts prior))
 :hints (("Goal" :use ((:instance ts-mp-signed-64-after-its-own-word (v (ts-mp-scaled-activation parts prior)))
    (:instance ts-mp-scaled-value-fits (w (ts-mp-gained-value (ts-nw-prep parts) prior)))
    (:instance ts-mp-gain-product-and-size (pins (ts-nw-prep parts))))
    :in-theory (union-theories '(ts-mp-scaled-activation acl2::logext-identity (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-mp-the-divide-operands-from-the-single-reached-row-entry
 (let ((pins (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos)
               (ts-nw-aligned-p 0 row pos (car pins) prior) (ts-run-contacts-p pins prior)
               (ts-factor-data-p 94 (ts-mp-env-at 2 pins prior)) (unsigned-byte-p 48 (ts-mp-denominator parts prior)))
      (and (equal (ts-nw-numerator parts prior) (loghead 64 (ts-mp-scaled-activation parts prior)))
           (equal (logext 64 (ts-nw-numerator parts prior)) (ts-mp-scaled-activation parts prior))
           (equal (ts-nw-denominator parts prior) (ts-mp-denominator parts prior)))))
 :hints (("Goal" :use ((:instance ts-mp-the-reached-normalization-row-establishes-its-first-eighteen-clock-conditions (pins (ts-nw-prep parts)) (n 18))
       (:instance ts-mp-the-physical-divide-issues-the-gain-weighted-activation-times-512 (pins (ts-nw-prep parts)))
       (:instance ts-mp-the-physical-divide-issues-the-preceding-denominator-register (pins (ts-nw-prep parts)))
       ts-nw-the-normalization-preparation-uses-144-clocks ts-mp-scaling-is-exact-in-the-signed-64-bit-word)
   :in-theory (union-theories '(ts-mp-denominator ts-mp-scaled-activation ts-nw-numerator ts-nw-denominator ts-mp-issue-at-index-18
          (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-mp-reference-activation (parts prior)
 (loghead 16 (acl2::tp-value :sat (list (list :a
    (acl2::tp-value :div (list (list :immediate (ts-mp-scaled-activation parts prior)) (list :immediate (ts-mp-denominator parts prior)))))))))
(local (defthmd ts-mp-denominator-fits-port
 (implies (unsigned-byte-p 47 x) (unsigned-byte-p 48 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-mp-one-complete-row-stores-the-scaled-gain-product-divided-by-its-denominator
 (let ((prep (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (ts-factor-data-p 94 (ts-mp-env-at 2 prep prior)) (unsigned-byte-p 47 (ts-mp-denominator parts prior)) (posp (ts-mp-denominator parts prior)))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-mp-reference-activation parts prior) (ts-head-activation-column-word probe prior)))))
 :hints (("Goal" :use (ts-mp-the-divide-operands-from-the-single-reached-row-entry ts-nw-the-reached-row-writes-the-rounded-and-clipped-activation
       (:instance ts-mp-denominator-fits-port (x (ts-mp-denominator parts prior))))
   :in-theory (union-theories '(ts-nw-row-p ts-nw-operands-p ts-nw-reference-activation ts-nw-reference-division ts-mp-reference-activation
        bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
