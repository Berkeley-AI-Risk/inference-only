; Follow the original row and scalar values on the same input history to the actual SwiGLU arithmetic clocks.
(in-package "SV")
(include-book "fitted-trained-swiglu-scalar-operations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-ft-width (slot) (if (equal slot :e) 32 64))
(defun ts-ft-reg (slot operand next)
 (ts-launch-word (ts-ft-width slot)
     (cons "core" (case slot (:a (if operand "a_operand" "a_q")) (:b (if operand "b_operand" "b_q")) (otherwise (if operand "e_operand" "e_q")))) next))
(defun ts-ft-readers (slot) (case slot (:a '(76 79 81 82)) (:b '(79 82 83)) (otherwise '(77 80))))
(defun ts-ft-nonwriters (slot) (case slot (:a '(76 78 79)) (:b '(75 76 77 80 81)) (otherwise '(75 77 78 79 80 81 82 83))))
(defun ts-ft-guard (slot age)
 (m5d-vg-all (list (ts-gm-clock (ts-ft-readers slot) age)
     (ts-head-clock-sized (ts-ft-width slot) (ts-ft-reg slot (not (equal age 0)) nil)))))
(defun ts-ft-input-port (slot age actual)
 (ts-qd-selected (ts-ft-guard slot age) (if actual (ts-ft-reg slot t t) (ts-ft-reg slot (not (equal age 0)) nil))))
(defun ts-ft-frame-guard (slot)
 (m5d-vg-all (list (ts-gm-sites (ts-ft-nonwriters slot)) (ts-head-clock-sized (ts-ft-width slot) (ts-ft-reg slot nil nil)))))
(defun ts-ft-frame-port (slot next)
 (ts-qd-selected (ts-ft-frame-guard slot) (ts-ft-reg slot nil next)))
(ts-factor-compare (ts-ft-input-port :a 0 t) (ts-ft-input-port :a 0 nil) ts-ft-a-0)
(ts-factor-compare (ts-ft-input-port :a 1 t) (ts-ft-input-port :a 1 nil) ts-ft-a-1)
(ts-factor-compare (ts-ft-frame-port :a t) (ts-ft-frame-port :a nil) ts-ft-a-holds)
(ts-factor-compare (ts-ft-input-port :b 0 t) (ts-ft-input-port :b 0 nil) ts-ft-b-0)
(ts-factor-compare (ts-ft-input-port :b 1 t) (ts-ft-input-port :b 1 nil) ts-ft-b-1)
(ts-factor-compare (ts-ft-frame-port :b t) (ts-ft-frame-port :b nil) ts-ft-b-holds)
(ts-factor-compare (ts-ft-input-port :e 0 t) (ts-ft-input-port :e 0 nil) ts-ft-e-0)
(ts-factor-compare (ts-ft-input-port :e 1 t) (ts-ft-input-port :e 1 nil) ts-ft-e-1)
(ts-factor-compare (ts-ft-frame-port :e t) (ts-ft-frame-port :e nil) ts-ft-e-holds)

(local (defthmd ts-ft-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ft-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ft-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ft-known-equality ts-ft-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-ft-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-ft-readers-and-nonwriters-are-pcs
 (implies (member-equal slot '(:a :b :e))
    (and (integer-listp (ts-ft-readers slot)) (integer-listp (ts-ft-nonwriters slot)) (natp (ts-ft-width slot))))
 :hints (("Goal" :in-theory (enable ts-ft-readers ts-ft-nonwriters ts-ft-width member-equal)))))
(local (defthmd ts-ft-each-physical-read-and-hold-was-checked
 (implies (and (member-equal slot '(:a :b :e)) (member-equal age '(0 1)))
   (equal (svex-eval (ts-ft-input-port slot age t) env) (svex-eval (ts-ft-input-port slot age nil) env)))
 :hints (("Goal" :use (ts-ft-a-0 ts-ft-a-1 ts-ft-b-0 ts-ft-b-1 ts-ft-e-0 ts-ft-e-1)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defun ts-ft-read-p (slot pc age env)
 (and (member-equal slot '(:a :b :e)) (member-equal pc (ts-ft-readers slot)) (member-equal age '(0 1)) (ts-factor-clock-p pc age env)
    (unsigned-byte-p (ts-ft-width slot) (svex-eval (ts-ft-reg slot (not (equal age 0)) nil) env))))
(local (defthmd ts-ft-read-guard-is-one
 (implies (ts-ft-read-p slot pc age env) (equal (svex-eval (ts-ft-guard slot age) env) 1))
 :hints (("Goal" :use ((:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-ft-readers slot))))
      :in-theory (union-theories '(ts-ft-read-p ts-ft-guard ts-ft-readers-and-nonwriters-are-pcs ts-product-clock-defined-size-makes-the-test-true
        ts-ft-eval-bitand m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons
       (:e natp) (:e integerp) (:e 4vec-bitand) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ft-the-fitted-scalar-latch-fetches-on-zero-and-holds-on-one
 (implies (ts-ft-read-p slot pc age env)
  (equal (svex-eval (ts-ft-reg slot t t) env) (svex-eval (ts-ft-reg slot (not (equal age 0)) nil) env)))
 :hints (("Goal" :use (ts-ft-each-physical-read-and-hold-was-checked ts-ft-read-guard-is-one
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-ft-guard slot age)) (rhs (ts-ft-reg slot t t)))
     (:instance ts-probability-true-guard-selects-the-expression (en (ts-ft-guard slot age)) (rhs (ts-ft-reg slot (not (equal age 0)) nil))))
   :in-theory (union-theories '(ts-ft-input-port ts-qd-selected ts-ft-read-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ft-each-physical-frame-was-checked
 (implies (member-equal slot '(:a :b :e))
    (equal (svex-eval (ts-ft-frame-port slot t) env) (svex-eval (ts-ft-frame-port slot nil) env)))
 :hints (("Goal" :use (ts-ft-a-holds ts-ft-b-holds ts-ft-e-holds)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defun ts-ft-framed-p (slot env)
 (and (member-equal slot '(:a :b :e)) (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-ft-nonwriters slot))))
(local (defthmd ts-ft-frame-guard-is-one
 (implies (and (ts-ft-framed-p slot env) (unsigned-byte-p (ts-ft-width slot) (svex-eval (ts-ft-reg slot nil nil) env)))
     (equal (svex-eval (ts-ft-frame-guard slot) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ft-framed-p ts-ft-frame-guard ts-ft-sites-equality ts-ft-readers-and-nonwriters-are-pcs
          ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-ft-eval-bitand ts-row-eval-of-integer
          (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ft-intervening-instructions-keep-the-original-scalar
 (implies (and (ts-ft-framed-p slot env) (unsigned-byte-p (ts-ft-width slot) (svex-eval (ts-ft-reg slot nil nil) env)))
      (equal (svex-eval (ts-ft-reg slot nil t) env) (svex-eval (ts-ft-reg slot nil nil) env)))
 :hints (("Goal" :use (ts-ft-frame-guard-is-one ts-ft-each-physical-frame-was-checked
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ft-frame-guard slot)) (rhs (ts-ft-reg slot nil t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-ft-frame-guard slot)) (rhs (ts-ft-reg slot nil nil))))
    :in-theory (union-theories '(ts-ft-frame-port ts-qd-selected ts-ft-framed-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (defthmd ts-ft-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-ft-adjacent
 (implies (natp i)
   (equal (ts-mp-env-at (1+ i) pins prior) (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-ft-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-ft-count (j) (if (zp j) 0 (1+ (ts-ft-count (1- j))))))
(local (defthmd ts-ft-index-addition
 (implies (and (natp j) (natp k))
    (and (equal (nfix k) k) (equal (nfix j) j) (natp (+ k j))
      (implies (posp j) (and (natp (1- j)) (posp (+ k j)) (equal (+ k -1 j) (1- (+ k j)))
                              (equal (nfix (1- j)) (1- j))))))))
(defthmd ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
 (implies (and (natp k) (natp j))
   (equal (ts-mp-state-at j (nthcdr k pins) (ts-mp-state-at k pins prior))
          (ts-mp-state-at (+ k j) pins prior)))
 :hints (("Goal" :induct (ts-ft-count j)
      :in-theory (e/d (ts-ft-count ts-ft-index-addition acl2::nth-of-nthcdr) (ts-mp-state-at nth nthcdr ts-row-state-after)))
   ("Subgoal *1/2" :use ((:instance (:definition ts-mp-state-at) (n (+ k j)))
      (:instance (:definition ts-mp-state-at) (n j) (pins (nthcdr k pins)) (prior (ts-mp-state-at k pins prior)))))
   ("Subgoal *1/1" :expand ((:free (ps st) (ts-mp-state-at 0 ps st))) :cases ((equal j 0)))))
(defthmd ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
 (implies (and (natp k) (natp j))
  (equal (ts-mp-env-at j (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k j) pins prior)))
 :hints (("Goal" :in-theory (e/d (ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr ts-mp-env-at)
                     (ts-qn-env ts-mp-state-at nth nthcdr)))))
(defthmd ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes
 (implies (and (member-equal slot '(:a :b :e)) (booleanp operand) (natp i) (ts-qn-bits-p (nth i pins)))
  (equal (svex-eval (ts-ft-reg slot operand nil) (ts-mp-env-at (1+ i) pins prior)) (svex-eval (ts-ft-reg slot operand t) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-ft-adjacent (:instance ts-rad-a-physical-state-word-follows-one-clock
    (width (ts-ft-width slot)) (path (cons "core" (case slot (:a (if operand "a_operand" "a_q")) (:b (if operand "b_operand" "b_q")) (otherwise (if operand "e_operand" "e_q")))))
    (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-ft-reg ts-ft-width ts-mp-env-at (:e ts-head-weight-path-compatible-p) member-equal booleanp
        car-cons cdr-cons (:e integerp) (:e car) (:e cdr) (:e consp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ft-variable (slot operand i pins prior) (svex-eval (ts-ft-reg slot operand nil) (ts-mp-env-at i pins prior)))
(defthmd ts-ft-fetch-and-hold-bring-the-original-scalar-to-arithmetic-issue
 (let ((v (ts-ft-variable slot nil i pins prior)))
  (implies (and (member-equal slot '(:a :b :e)) (member-equal pc (ts-ft-readers slot)) (natp i)
     (unsigned-byte-p (ts-ft-width slot) v) (ts-qn-bits-p (nth i pins)) (ts-qn-bits-p (nth (1+ i) pins))
     (ts-factor-clock-p pc 0 (ts-mp-env-at i pins prior)) (ts-factor-clock-p pc 1 (ts-mp-env-at (1+ i) pins prior)))
    (and (equal (ts-ft-variable slot t (1+ i) pins prior) v) (equal (ts-ft-variable slot t (+ 2 i) pins prior) v))))
 :hints (("Goal" :use ((:instance ts-ft-index-addition (k 1) (j i)) (:instance ts-ft-the-fitted-scalar-latch-fetches-on-zero-and-holds-on-one (age 0) (env (ts-mp-env-at i pins prior)))
    (:instance ts-ft-the-fitted-scalar-latch-fetches-on-zero-and-holds-on-one (age 1) (env (ts-mp-env-at (1+ i) pins prior)))
    (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (operand t)) (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (operand t) (i (1+ i))))
   :in-theory (union-theories '(ts-ft-variable ts-ft-read-p ts-ft-next-index-arithmetic acl2::fold-consts-in-+ acl2::commutativity-2-of-+
      associativity-of-+ commutativity-of-+ (:e binary-+) (:e not) (:e natp) (:e equal) (:e booleanp) (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ft-next-span-index
 (implies (and (natp k) (posp n))
  (and (natp (+ k (1- n))) (equal (1+ (+ k (1- n))) (+ k n))))))
(defun ts-ft-framed-span-p (n k slot pins prior)
 (if (zp n) t (let ((i (+ k (1- n))))
   (and (ts-qn-bits-p (nth i pins)) (ts-ft-framed-p slot (ts-mp-env-at i pins prior))
        (ts-ft-framed-span-p (1- n) k slot pins prior)))))
(local (defthmd ts-ft-one-framed-scalar-clock
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (ts-ft-framed-p slot (ts-mp-env-at i pins prior))
          (unsigned-byte-p (ts-ft-width slot) (ts-ft-variable slot nil i pins prior)))
  (equal (ts-ft-variable slot nil (1+ i) pins prior) (ts-ft-variable slot nil i pins prior)))
 :hints (("Goal" :use ((:instance ts-ft-intervening-instructions-keep-the-original-scalar (env (ts-mp-env-at i pins prior)))
   (:instance ts-ft-scalars-at-the-next-clock-read-the-actual-register-writes (operand nil)))
  :in-theory (union-theories '(ts-ft-variable ts-ft-framed-p (:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ft-a-finite-span-of-nonwriters-preserves-the-scalar
 (implies (and (natp k) (natp n) (ts-ft-framed-span-p n k slot pins prior)
     (unsigned-byte-p (ts-ft-width slot) (ts-ft-variable slot nil k pins prior)))
   (equal (ts-ft-variable slot nil (+ k n) pins prior) (ts-ft-variable slot nil k pins prior)))
 :hints (("Goal" :induct (ts-ft-count n) :in-theory (e/d (ts-ft-count ts-ft-framed-span-p) (ts-ft-variable ts-ft-width ts-ft-framed-p ts-mp-env-at nth ts-qn-bits-p unsigned-byte-p)))
    ("Subgoal *1/2" :use ((:instance ts-ft-one-framed-scalar-clock (i (+ k (1- n)))) ts-ft-next-span-index))))
(defun ts-ft-ram-span-p (n gatep pins prior)
 (if (zp n) t (let* ((i (1- n)) (pc (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior))))
   (and (ts-qn-bits-p (nth i pins)) (unsigned-byte-p 8 pc) (not (member-equal pc (ts-gw-writers gatep)))
        (ts-ft-ram-span-p i gatep pins prior)))))
(defthmd ts-ft-a-finite-span-of-nonwriters-preserves-every-feed-forward-row
 (implies (and (booleanp gatep) (natp n) (unsigned-byte-p 9 probe) (ts-ft-ram-span-p n gatep pins prior))
   (equal (ts-gw-word gatep probe (ts-mp-state-at n pins prior)) (ts-gw-word gatep probe prior)))
 :hints (("Goal" :induct (ts-ft-count n) :in-theory (e/d (ts-ft-count ts-ft-ram-span-p ts-mp-env-at)
      (ts-gw-word ts-row-state-after ts-mp-state-at ts-qn-bits-p ts-qn-env svex-eval ts-launch-observe ts-gw-writers nth unsigned-byte-p)))
    ("Subgoal *1/2" :expand ((ts-mp-state-at n pins prior)) :use ((:instance ts-gw-only-the-designated-instructions-can-change-a-feed-forward-cell
      (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))))
    ("Subgoal *1/1" :expand ((:free (ps st) (ts-mp-state-at 0 ps st))))))
(local (defthmd ts-ft-gate-and-up-bank-names
 (implies (member-equal bank '(:gate :up))
   (equal (ts-fr-word bank row prior) (ts-gw-word (equal bank :gate) row prior)))
 :hints (("Goal" :in-theory (enable ts-fr-word ts-fr-plane-word ts-gw-word ts-gw-plane ts-fr-path ts-gw-path ts-fr-bank-name member-equal)))))
(local (defthmd ts-ft-indexes-after-two-edges
 (implies (natp k) (and (natp (1+ k)) (equal (+ 1 (+ 1 k)) (+ 2 k)) (equal (+ -1 (+ 2 k)) (+ 1 k)) (posp (+ 2 k))))))
(local (defthmd ts-ft-environment-after-two-edges
 (implies (natp k)
    (equal (ts-factor-rising-env (nth (1+ k) pins) (nth (+ 2 k) pins) (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)))
           (ts-mp-env-at (+ 2 k) pins prior)))
 :hints (("Goal" :use ((:instance (:definition ts-mp-state-at) (n (1+ k))) (:instance (:definition ts-mp-state-at) (n (+ 2 k))))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env ts-ft-next-index-arithmetic ts-ft-indexes-after-two-edges natp zp)
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ft-a-later-swiglu-read-sees-the-cell-from-the-beginning-of-the-row
 (let ((gatep (equal bank :gate)) (st (ts-mp-state-at k pins prior)))
 (implies (and (member-equal bank '(:gate :up)) (natp k) (unsigned-byte-p 9 row) (ts-ft-ram-span-p k gatep pins prior)
     (ts-fr-read-p pc bank row (nth k pins) (nth (1+ k) pins) st))
    (equal (svex-eval (ts-fr-output bank) (ts-mp-env-at (+ 2 k) pins prior)) (ts-gw-word gatep row prior))))
 :hints (("Goal" :use ((:instance ts-fr-two-fitted-clocks-deliver-the-selected-original-forty-bit-row
    (p (nth k pins)) (q (nth (1+ k) pins)) (r (nth (+ 2 k) pins)) (prior (ts-mp-state-at k pins prior)))
    (:instance ts-ft-a-finite-span-of-nonwriters-preserves-every-feed-forward-row (gatep (equal bank :gate)) (probe row) (n k))
    ts-ft-environment-after-two-edges)
   :in-theory (union-theories '(ts-ft-gate-and-up-bank-names ts-fr-read-p
     (:e booleanp) booleanp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
