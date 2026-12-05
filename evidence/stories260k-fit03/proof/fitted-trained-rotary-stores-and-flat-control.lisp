; Verify the rotary saturation writes and follow all 14,592 physical instruction clocks through the start of cache copy.
(in-package "SV")
(include-book "fitted-trained-rotary-scalar-divisions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-rs-sites* '(28 29 36 37))
(defun ts-rs-scalar (pc operand next)
 (ts-norm-a (if (member-equal pc '(28 36)) (if operand "b_operand" "b_q") (if operand "c_operand" "c_q")) next))
(defun ts-rs-source (pc age)
 (cond ((equal age 0) (ts-rs-scalar pc nil nil)) ((member-equal age '(1 2)) (ts-rs-scalar pc t nil))
       (t (ts-ps-lane nil))))
(defun ts-rs-clamp (pc)
 (s14-public-limit-term 40 (svex-call 'signx (list 16 (ts-norm-clamped (ts-rs-scalar pc t nil))))))
(defun ts-rs-clip-output (pc age actual)
 (case age ((0 1) (if actual (ts-rs-scalar pc t t) (ts-rs-source pc age)))
   (2 (if actual (ts-ps-lane t) (ts-rs-clamp pc)))
   (7 (if actual (ts-head-score-word-form "head_score" 40) (ts-ps-lane nil)))
   (otherwise (ts-ps-lane actual))))
(defun ts-rs-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized (if (member-equal age '(0 1 2)) 64 40) (ts-rs-source pc age)))))
(defun ts-rs-port (pc age actual) (ts-qd-selected (ts-rs-guard pc age) (ts-rs-clip-output pc age actual)))
(ts-factor-compare (ts-rs-port 28 0 t) (ts-rs-port 28 0 nil) ts-rs-28-0)
(ts-factor-compare (ts-rs-port 28 1 t) (ts-rs-port 28 1 nil) ts-rs-28-1)
(ts-factor-compare (ts-rs-port 28 2 t) (ts-rs-port 28 2 nil) ts-rs-28-2)
(ts-factor-compare (ts-rs-port 28 3 t) (ts-rs-port 28 3 nil) ts-rs-28-3)
(ts-factor-compare (ts-rs-port 28 4 t) (ts-rs-port 28 4 nil) ts-rs-28-4)
(ts-factor-compare (ts-rs-port 28 5 t) (ts-rs-port 28 5 nil) ts-rs-28-5)
(ts-factor-compare (ts-rs-port 28 6 t) (ts-rs-port 28 6 nil) ts-rs-28-6)
(ts-factor-compare (ts-rs-port 28 7 t) (ts-rs-port 28 7 nil) ts-rs-28-7)
(ts-factor-compare (ts-rs-port 29 0 t) (ts-rs-port 29 0 nil) ts-rs-29-0)
(ts-factor-compare (ts-rs-port 29 1 t) (ts-rs-port 29 1 nil) ts-rs-29-1)
(ts-factor-compare (ts-rs-port 29 2 t) (ts-rs-port 29 2 nil) ts-rs-29-2)
(ts-factor-compare (ts-rs-port 29 3 t) (ts-rs-port 29 3 nil) ts-rs-29-3)
(ts-factor-compare (ts-rs-port 29 4 t) (ts-rs-port 29 4 nil) ts-rs-29-4)
(ts-factor-compare (ts-rs-port 29 5 t) (ts-rs-port 29 5 nil) ts-rs-29-5)
(ts-factor-compare (ts-rs-port 29 6 t) (ts-rs-port 29 6 nil) ts-rs-29-6)
(ts-factor-compare (ts-rs-port 29 7 t) (ts-rs-port 29 7 nil) ts-rs-29-7)
(ts-factor-compare (ts-rs-port 36 0 t) (ts-rs-port 36 0 nil) ts-rs-36-0)
(ts-factor-compare (ts-rs-port 36 1 t) (ts-rs-port 36 1 nil) ts-rs-36-1)
(ts-factor-compare (ts-rs-port 36 2 t) (ts-rs-port 36 2 nil) ts-rs-36-2)
(ts-factor-compare (ts-rs-port 36 3 t) (ts-rs-port 36 3 nil) ts-rs-36-3)
(ts-factor-compare (ts-rs-port 36 4 t) (ts-rs-port 36 4 nil) ts-rs-36-4)
(ts-factor-compare (ts-rs-port 36 5 t) (ts-rs-port 36 5 nil) ts-rs-36-5)
(ts-factor-compare (ts-rs-port 36 6 t) (ts-rs-port 36 6 nil) ts-rs-36-6)
(ts-factor-compare (ts-rs-port 36 7 t) (ts-rs-port 36 7 nil) ts-rs-36-7)
(ts-factor-compare (ts-rs-port 37 0 t) (ts-rs-port 37 0 nil) ts-rs-37-0)
(ts-factor-compare (ts-rs-port 37 1 t) (ts-rs-port 37 1 nil) ts-rs-37-1)
(ts-factor-compare (ts-rs-port 37 2 t) (ts-rs-port 37 2 nil) ts-rs-37-2)
(ts-factor-compare (ts-rs-port 37 3 t) (ts-rs-port 37 3 nil) ts-rs-37-3)
(ts-factor-compare (ts-rs-port 37 4 t) (ts-rs-port 37 4 nil) ts-rs-37-4)
(ts-factor-compare (ts-rs-port 37 5 t) (ts-rs-port 37 5 nil) ts-rs-37-5)
(ts-factor-compare (ts-rs-port 37 6 t) (ts-rs-port 37 6 nil) ts-rs-37-6)
(ts-factor-compare (ts-rs-port 37 7 t) (ts-rs-port 37 7 nil) ts-rs-37-7)

(defun ts-rs-current (pc age env) (svex-eval (ts-rs-source pc age) env))
(defun ts-rs-reference (pc word) (declare (ignore pc)) (loghead 40 (logext 16 (ts-norm-reference-word word))))
(defun ts-rs-expected (pc age word) (if (member-equal age '(0 1 2)) word (ts-rs-reference pc word)))
(defun ts-rs-ready-p (pc age env) (and (member-equal pc *ts-rs-sites*) (ts-norm-age-p age) (ts-factor-clock-p pc age env)))
(local (defthmd ts-rs-reference-is-forty-bits
 (unsigned-byte-p 40 (ts-rs-reference pc word))
 :hints (("Goal" :in-theory (union-theories '(ts-rs-reference bitops::unsigned-byte-p-of-loghead
     (:e nfix) (:e <) (:e integerp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-rs-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rs-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rs-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-rs-known-equality m5d-vg-all ts-rs-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-rs-expected-source-establishes-the-guard
 (implies (and (ts-rs-ready-p pc age env) t
          (unsigned-byte-p 64 word) (equal (ts-rs-current pc age env) (ts-rs-expected pc age word)))
    (equal (svex-eval (ts-rs-guard pc age) env) 1))
 :hints (("Goal" :use (ts-rs-reference-is-forty-bits) :in-theory (union-theories '(ts-rs-ready-p ts-norm-age-p
   ts-rs-expected ts-rs-current ts-rs-guard ts-rs-source ts-rs-cursor-value
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-rs-eval-bitand ts-row-eval-of-integer
   member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e integerp) (:e natp) (:e 4vec-bitand) (:e consp) (:e endp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-mapped-cones
 (implies (and (member-equal pc *ts-rs-sites*) (ts-norm-age-p age) t)
   (equal (svex-eval (ts-rs-port pc age t) env) (svex-eval (ts-rs-port pc age nil) env)))
 :hints (("Goal" :use (ts-rs-28-0 ts-rs-28-1 ts-rs-28-2 ts-rs-28-3 ts-rs-28-4 ts-rs-28-5 ts-rs-28-6 ts-rs-28-7 ts-rs-29-0 ts-rs-29-1 ts-rs-29-2 ts-rs-29-3 ts-rs-29-4 ts-rs-29-5 ts-rs-29-6 ts-rs-29-7 ts-rs-36-0 ts-rs-36-1 ts-rs-36-2 ts-rs-36-3 ts-rs-36-4 ts-rs-36-5 ts-rs-36-6 ts-rs-36-7 ts-rs-37-0 ts-rs-37-1 ts-rs-37-2 ts-rs-37-3 ts-rs-37-4 ts-rs-37-5 ts-rs-37-6 ts-rs-37-7)
   :in-theory (union-theories '(ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
        (theory 'minimal-theory))))))
(defthmd ts-rs-each-rotary-clip-transfers-the-addressed-scalar
 (implies (and (ts-rs-ready-p pc age env) t
      (unsigned-byte-p 64 word) (equal (ts-rs-current pc age env) (ts-rs-expected pc age word)))
   (equal (svex-eval (ts-rs-clip-output pc age t) env) (svex-eval (ts-rs-clip-output pc age nil) env)))
 :hints (("Goal" :use (ts-rs-expected-source-establishes-the-guard ts-rs-mapped-cones
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rs-guard pc age)) (rhs (ts-rs-clip-output pc age t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-rs-guard pc age)) (rhs (ts-rs-clip-output pc age nil))))
   :in-theory (union-theories '(ts-rs-port ts-rs-ready-p ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rs-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env)))
   (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-rs-the-clipped-output-is-the-sign-extended-service-result
 (let ((word (svex-eval (ts-rs-scalar pc t nil) env)))
   (implies (unsigned-byte-p 64 word)
     (equal (svex-eval (ts-rs-clamp pc) env) (loghead 40 (logext 16 (ts-norm-reference-word word))))))
 :hints (("Goal" :use ((:instance ts-norm-clamped-word-is-the-reference-result (form (ts-rs-scalar pc t nil)))
                       (:instance ts-norm-reference-is-sixteen-bits (word (svex-eval (ts-rs-scalar pc t nil) env))))
   :in-theory (union-theories '(ts-rs-clamp ts-rng-width-on-an-integer ts-rs-numeric-sign acl2::unsigned-byte-p-forward
       (:t logext) (:t loghead) (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-observing-the-data-register-reads-the-preceding-write
  (implies (and (member-equal name '(("core" . "b_operand") ("core" . "c_operand") ("core" . "simple_value")))
                (member-equal width '(40 64)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rs-the-fitted-storage-pipeline-carries-each-scalar-to-its-write
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-rs-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-rs-current pc age before) (ts-rs-expected pc age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-rs-reference pc word))
        (equal (ts-rs-current pc (1+ age) after) (ts-rs-expected pc (1+ age) word)))))
 :hints (("Goal" :use ((:instance ts-rs-each-rotary-clip-transfers-the-addressed-scalar (env (ts-row-edge-env rst rx prior)))
                      (:instance ts-rs-the-clipped-output-is-the-sign-extended-service-result (env (ts-row-edge-env rst rx prior))))
   :cases ((member-equal pc '(28 36)))
   :in-theory (union-theories '(ts-rs-clip-output ts-rs-expected ts-rs-current ts-rs-source ts-rs-reference ts-ps-lane ts-rs-scalar
          ts-norm-output ts-norm-kind ts-norm-sides ts-norm-a ts-norm-age-p ts-rs-observing-the-data-register-reads-the-preceding-write
          ts-row-eval-of-integer member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e integerp)
          (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-rs-count (n) (if (zp n) 0 (1+ (ts-rs-count (1- n))))))
(local (defthmd ts-rs-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-rs-count n) :in-theory (union-theories '((:induction ts-rs-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-index
 (implies (ts-norm-age-p i) (and (natp i) (< i 8) (not (zp (1+ i))) (equal (+ -1 1 i) i)))
 :hints (("Goal" :in-theory (enable ts-norm-age-p natp zp)))))
(local (defthmd ts-rs-one-indexed-edge
 (let ((env (ts-mp-env-at i pins prior)) (kind pc))
 (implies (and (member-equal pc *ts-rs-sites*) (ts-norm-age-p i) (ts-ssm-window-p 8 pc pins prior)
      (unsigned-byte-p 64 word) (equal (ts-rs-current kind i env) (ts-rs-expected kind i word)))
    (if (equal i 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) env) (ts-rs-reference kind word))
        (equal (ts-rs-current kind (1+ i) (ts-mp-env-at (1+ i) pins prior)) (ts-rs-expected kind (1+ i) word)))))
 :hints (("Goal" :use (ts-rs-index (:instance ts-rs-window-clock (n 8))
       (:instance ts-rs-the-fitted-storage-pipeline-carries-each-scalar-to-its-write (age i) (prior (ts-mp-state-at i pins prior))
          (rst (car (nth i pins))) (rx (cadr (nth i pins))) (next-rst (car (nth (1+ i) pins))) (next-rx (cadr (nth (1+ i) pins)))))
    :expand ((ts-mp-state-at (1+ i) pins prior))
    :in-theory (union-theories '(ts-rs-ready-p ts-mp-env-at ts-qn-env ts-qn-bits-p
       ts-head-clock-state-after-uses-the-two-pin-bits ts-rs-index natp zp (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-complete-pipeline
 (let ((kind pc))
 (implies (and (member-equal pc *ts-rs-sites*) (ts-ssm-window-p 8 pc pins prior) (unsigned-byte-p 64 word)
       (equal (ts-rs-current kind 0 (ts-mp-env-at 0 pins prior)) (ts-rs-expected kind 0 word)))
  (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) (ts-rs-reference kind word))))
 :hints (("Goal" :use ((:instance ts-rs-one-indexed-edge (i 0)) (:instance ts-rs-one-indexed-edge (i 1)) (:instance ts-rs-one-indexed-edge (i 2)) (:instance ts-rs-one-indexed-edge (i 3)) (:instance ts-rs-one-indexed-edge (i 4)) (:instance ts-rs-one-indexed-edge (i 5)) (:instance ts-rs-one-indexed-edge (i 6)) (:instance ts-rs-one-indexed-edge (i 7)))
    :in-theory (union-theories '((:e ts-norm-age-p) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-rs-input (pc pins prior) (svex-eval (ts-rs-scalar pc nil nil) (ts-mp-env-at 0 pins prior)))
(defthmd ts-rs-the-eight-clocks-present-the-saturated-original-scalar-on-the-query-or-key-write-bus
 (implies (and (member-equal pc *ts-rs-sites*) (ts-ssm-window-p 8 pc pins prior) (unsigned-byte-p 64 (ts-rs-input pc pins prior)))
   (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) (ts-rs-reference pc (ts-rs-input pc pins prior))))
 :hints (("Goal" :use ((:instance ts-rs-complete-pipeline (word (ts-rs-input pc pins prior))))
  :in-theory (union-theories '(ts-rs-input ts-rs-current ts-rs-source ts-rs-expected (:e equal) (:e member-equal)) (theory 'minimal-theory)))))

(defun ts-rs-bank (pc) (if (member-equal pc '(28 29)) :q :k))
(defun ts-rs-cell-index (pc row) (logapp 1 (if (member-equal pc '(28 36)) 0 1) row))
(defun ts-rs-rows-p (n row pins prior)
 (if (zp n) t (and (equal (svex-eval (ts-gain-row) (ts-mp-env-at (1- n) pins prior)) row) (ts-rs-rows-p (1- n) row pins prior))))
(defun ts-rs-entry-p (pc row pins prior)
 (and (member-equal pc *ts-rs-sites*) (unsigned-byte-p (if (eq (ts-rs-bank pc) :q) 5 4) row)
      (ts-rs-rows-p 8 row pins prior) (ts-ssm-window-p 8 pc pins prior)))
(local (defthmd ts-rs-row-at
 (implies (and (natp n) (natp i) (< i n) (ts-rs-rows-p n row pins prior)) (equal (svex-eval (ts-gain-row) (ts-mp-env-at i pins prior)) row))
 :hints (("Goal" :induct (ts-rs-count n) :in-theory (union-theories '((:induction ts-rs-count) ts-rs-rows-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-byte-bounds
 (implies (and (member-equal pc *ts-rs-sites*) (unsigned-byte-p (if flag 5 4) row) (unsigned-byte-p 3 i))
      (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 i) (natp i) (< i 8) (unsigned-byte-p 10 row)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp member-equal)))))
(local (defthmd ts-rs-bounds
 (implies (and (ts-rs-entry-p pc row pins prior) (unsigned-byte-p 3 i))
     (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 i) (natp i) (< i 8) (unsigned-byte-p 10 row)))
 :hints (("Goal" :use ((:instance ts-rs-byte-bounds (flag (eq (ts-rs-bank pc) :q)))) :in-theory (union-theories '(ts-rs-entry-p) (theory 'minimal-theory))))))
(local (defthmd ts-rs-clock
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-rs-entry-p pc row pins prior) (unsigned-byte-p 3 i))
   (and (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-launch-observe :pc) env) pc)
        (equal (svex-eval (ts-launch-observe :age) env) i) (equal (svex-eval (ts-gain-row) env) row))))
 :hints (("Goal" :use (ts-rs-bounds (:instance ts-rs-window-clock (n 8)) (:instance ts-rs-row-at (n 8)))
   :in-theory (union-theories '(ts-rs-entry-p ts-factor-clock-p ts-qa-clock-p (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-rs-cell-number
 (and (equal (loghead 6 (logapp 1 bit (loghead 5 row))) (logapp 1 bit (loghead 5 row)))
      (equal (loghead 5 (logapp 1 bit (loghead 4 row))) (logapp 1 bit (loghead 4 row)))) :rule-classes nil))
(local (defthmd ts-rs-destination
 (implies (and (member-equal pc *ts-rs-sites*) (member-equal bank *ts-qa-banks*) (unsigned-byte-p (if (eq (ts-rs-bank pc) :q) 5 4) row))
  (and (iff (member-equal pc (ts-qa-writers bank)) (equal bank (ts-rs-bank pc)))
       (implies (equal bank (ts-rs-bank pc)) (equal (ts-qa-destination bank pc row) (ts-rs-cell-index pc row)))))
 :hints (("Goal" :use ((:instance ts-rs-cell-number (bit 0)) (:instance ts-rs-cell-number (bit 1)))
   :in-theory (union-theories '(ts-rs-bank ts-rs-cell-index ts-qa-writers ts-qa-destination ts-fr-width member-equal car-cons cdr-cons acl2::loghead-identity
       (:e <) (:e car) (:e cdr) (:e consp) (:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rs-first-prior (equal (ts-mp-state-at 0 pins prior) prior) :hints (("Goal" :in-theory (enable ts-mp-state-at)))))
(local (defthmd ts-rs-next-state
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand (ts-mp-state-at (1+ i) pins prior)
     :in-theory (e/d (natp zp) (ts-mp-state-at ts-row-state-after))))))
(local (defthmd ts-rs-before
 (equal (ts-qn-env (nth i pins) (ts-mp-state-at i pins prior)) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory))))))
(local (defthmd ts-rs-step
 (let ((st (ts-mp-state-at i pins prior)) (env (ts-mp-env-at i pins prior)))
 (implies (and (ts-rs-entry-p pc row pins prior) (unsigned-byte-p 3 i)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at (1+ i) pins prior))
     (if (and (equal i 7) (equal bank (ts-rs-bank pc)) (equal (ts-rs-cell-index pc row) probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) env) 0)
          (ts-fr-word bank probe st)))))
 :hints (("Goal" :use (ts-rs-clock ts-rs-destination ts-rs-bounds ts-rs-next-state
      (:instance ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result
       (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-rs-before ts-rs-entry-p ts-qa-write-p (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rs-the-rotary-store-updates-only-its-even-or-odd-cell-on-the-eighth-edge
 (implies (and (ts-rs-entry-p pc row pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-rs-bank pc)) (equal (ts-rs-cell-index pc row) probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) 0)
          (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-rs-first-prior (:instance ts-rs-step (i 0))
     (:instance ts-rs-step (i 1))
     (:instance ts-rs-step (i 2))
     (:instance ts-rs-step (i 3))
     (:instance ts-rs-step (i 4))
     (:instance ts-rs-step (i 5))
     (:instance ts-rs-step (i 6))
     (:instance ts-rs-step (i 7)))
   :in-theory (union-theories '((:e binary-+) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-rs-physical-word (implies (unsigned-byte-p 40 x) (equal (4vec-concat 40 x 0) x)) :rule-classes nil))
(defthmd ts-rs-the-four-rotary-stores-write-the-original-saturated-value-and-preserve-every-other-projection-cell
 (let ((word (ts-rs-input pc pins prior)))
 (implies (and (ts-rs-entry-p pc row pins prior) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 word))
   (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
      (if (and (equal bank (ts-rs-bank pc)) (equal probe (ts-rs-cell-index pc row))) (ts-rs-reference pc word) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use (ts-rs-the-rotary-store-updates-only-its-even-or-odd-cell-on-the-eighth-edge
    ts-rs-the-eight-clocks-present-the-saturated-original-scalar-on-the-query-or-key-write-bus
    (:instance ts-rs-reference-is-forty-bits (word (ts-rs-input pc pins prior)))
    (:instance ts-rs-physical-word (x (ts-rs-reference pc (ts-rs-input pc pins prior)))))
  :in-theory (union-theories '(ts-rs-entry-p (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defconst *ts-rwalk-pcs* '(22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37))
(defun ts-rwalk-sum-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-rwalk-pcs*) (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-rwalk-sum-port (next)
 (ts-qd-selected (ts-rwalk-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-rwalk-sum-port t) (ts-rwalk-sum-port nil) ts-rwalk-physical-sum-holds)
(local (defthmd ts-rwalk-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rwalk-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-rwalk-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-rwalk-known-equality ts-rwalk-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-rwalk-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-rwalk-sum-guard-on
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-rwalk-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rwalk-sum-guard ts-rwalk-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-rwalk-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rwalk-rotary-instructions-hold-the-physical-sum-operand
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-rwalk-physical-sum-holds ts-rwalk-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rwalk-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-rwalk-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-rwalk-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-rwalk-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-rwalk-rotary-clocks-preserve-the-registered-sum
 (let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior))))
 :hints (("Goal" :use ((:instance ts-rwalk-follow-sum (q nil))
     (:instance ts-rwalk-rotary-instructions-hold-the-physical-sum-operand (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-factor-rising-env ts-ff-frame-the-sum-operand-reads-only-the-starting-register) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defun ts-rwalk-clock-p (s)
 (and (ts-body-canonical-active-p s) (ts-midexp-cursor s) (not (ts-div-source-case (nth 2 s)))
      (member-equal (nth 2 s) *ts-rwalk-pcs*)))
(local (defthmd ts-rwalk-four-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-rwalk-contacts
 (let ((s (ts-body-state env)))
 (implies (and (ts-rwalk-clock-p s) (ts-div-safe-flags-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)
        (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env)) (ts-div-source-ready-p env)
        (ts-factor-clock-p (nth 2 s) (nth 3 s) env)
        (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-rwalk-pcs*)
        (< (svex-eval (ts-launch-observe :pc) env) 99) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env))))
 :hints (("Goal" :use (ts-rwalk-four-fields ts-engine-op-is-the-program-opcode ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil))
     ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition)
  :in-theory (union-theories '(ts-rwalk-clock-p ts-midexp-cursor ts-factor-clock-p ts-engine-op ts-iter-extra-contacts-p
    ts-exp-inputs-ready-p ts-exp-numeric-issue-p ts-div-source-ready-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rwalk-each-live-rotary-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
 (implies (and (ts-rwalk-clock-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-rwalk-contacts (env (ts-qn-env p prior)))
    (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers)
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p q) (prior (ts-row-state-after prior p)))
    ts-rwalk-rotary-clocks-preserve-the-registered-sum
    ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle)
  :in-theory (union-theories '(ts-resreg-state-p ts-ff-frame-aux-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rwalk-domain (ell pos limit)
 (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)))
(defun ts-rwalk-slow (pc) (member-equal pc '(26 27 34 35)))
(defun ts-rwalk-point (pc age row ell pos limit) (list 1 0 pc age row 0 0 ell pos limit))
(defun ts-rwalk-after (pc age row ell pos limit)
 (cond ((< age (if (ts-rwalk-slow pc) 127 7)) (ts-rwalk-point pc (1+ age) row ell pos limit))
       ((and (equal pc 29) (< row 31)) (ts-rwalk-point 22 0 (1+ row) ell pos limit))
       ((and (equal pc 37) (< row 15)) (ts-rwalk-point 30 0 (1+ row) ell pos limit))
       ((member-equal pc '(29 37)) (ts-rwalk-point (1+ pc) 0 0 ell pos limit))
       (t (ts-rwalk-point (1+ pc) 0 row ell pos limit))))
(defun ts-rwalk-legal (pc age row ell pos limit)
 (and (member-equal pc *ts-rwalk-pcs*) (ts-rwalk-domain ell pos limit) (unsigned-byte-p (if (< pc 30) 5 4) row)
      (unsigned-byte-p (if (ts-rwalk-slow pc) 7 3) age)))
(defun ts-rwalk-step (pc age row ell pos limit)
 (let ((s (ts-rwalk-point pc age row ell pos limit)))
    (and (ts-rwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-rwalk-after pc age row ell pos limit)))))
(defmacro ts-rwalk-verify-site (pc name)
 `(local (fgl::def-fgl-thm ,name
   (let ((age (loghead ,(if (member-equal pc '(26 27 34 35)) 7 3) age)) (row (loghead ,(if (< pc 30) 5 4) row))
         (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
    (implies (ts-rwalk-domain ell pos limit) (ts-rwalk-step ,pc age row ell pos limit))) :rule-classes nil)))
(ts-rwalk-verify-site 22 ts-rwalk-site-22)
(ts-rwalk-verify-site 23 ts-rwalk-site-23)
(ts-rwalk-verify-site 24 ts-rwalk-site-24)
(ts-rwalk-verify-site 25 ts-rwalk-site-25)
(ts-rwalk-verify-site 26 ts-rwalk-site-26)
(ts-rwalk-verify-site 27 ts-rwalk-site-27)
(ts-rwalk-verify-site 28 ts-rwalk-site-28)
(ts-rwalk-verify-site 29 ts-rwalk-site-29)
(ts-rwalk-verify-site 30 ts-rwalk-site-30)
(ts-rwalk-verify-site 31 ts-rwalk-site-31)
(ts-rwalk-verify-site 32 ts-rwalk-site-32)
(ts-rwalk-verify-site 33 ts-rwalk-site-33)
(ts-rwalk-verify-site 34 ts-rwalk-site-34)
(ts-rwalk-verify-site 35 ts-rwalk-site-35)
(ts-rwalk-verify-site 36 ts-rwalk-site-36)
(ts-rwalk-verify-site 37 ts-rwalk-site-37)
(local (defthmd ts-rwalk-numeric-successor
 (implies (ts-rwalk-legal pc age row ell pos limit) (ts-rwalk-step pc age row ell pos limit))
 :hints (("Goal" :use (ts-rwalk-site-22 ts-rwalk-site-23 ts-rwalk-site-24 ts-rwalk-site-25 ts-rwalk-site-26 ts-rwalk-site-27 ts-rwalk-site-28 ts-rwalk-site-29 ts-rwalk-site-30 ts-rwalk-site-31 ts-rwalk-site-32 ts-rwalk-site-33 ts-rwalk-site-34 ts-rwalk-site-35 ts-rwalk-site-36 ts-rwalk-site-37)
    :in-theory (union-theories '(ts-rwalk-legal ts-rwalk-domain ts-rwalk-slow member-equal acl2::loghead-identity
      car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-rwalk-phase (i) (mod (nfix i) 304))
(defun ts-rwalk-slot (phase)
 (cond ((< phase 32) (logtail 3 phase)) ((< phase 160) 4) ((< phase 288) 5)
       ((< phase 296) 6) (t 7)))
(defun ts-rwalk-site (i)
 (if (equal i 14592) 38 (+ (if (< i 9728) 22 30) (ts-rwalk-slot (ts-rwalk-phase i)))))
(defun ts-rwalk-age (i)
 (let ((p (ts-rwalk-phase i))) (cond ((< p 32) (loghead 3 p)) ((< p 160) (- p 32)) ((< p 288) (- p 160)) (t (loghead 3 p)))))
(defun ts-rwalk-row (i)
 (cond ((< i 9728) (floor (nfix i) 304)) ((< i 14592) (- (floor (nfix i) 304) 32)) (t 0)))
(defun ts-rwalk-coordinate (i ell pos limit) (ts-rwalk-point (ts-rwalk-site i) (ts-rwalk-age i) (ts-rwalk-row i) ell pos limit))
(defun ts-rwalk-flat-step (i ell pos limit)
 (let ((pc (ts-rwalk-site i)) (age (ts-rwalk-age i)) (row (ts-rwalk-row i)))
  (and (ts-rwalk-legal pc age row ell pos limit)
       (equal (ts-rwalk-after pc age row ell pos limit) (ts-rwalk-coordinate (1+ i) ell pos limit)))))
(local (fgl::def-fgl-thm ts-rwalk-whole-layout
 (let ((i (loghead 14 idx)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
 (implies (and (< i 14592) (ts-rwalk-domain ell pos limit)) (ts-rwalk-flat-step i ell pos limit)))
 :rule-classes nil))
(local (defthmd ts-rwalk-index-width
 (implies (and (natp i) (< i 14592)) (unsigned-byte-p 14 i))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(defthmd ts-rwalk-every-rotary-clock-has-the-next-reference-instruction-coordinate
 (let ((s (ts-rwalk-coordinate i ell pos limit)))
 (implies (and (ts-rwalk-domain ell pos limit) (natp i) (< i 14592))
   (and (ts-rwalk-clock-p s) (equal (ts-body-next-coordinate s) (ts-rwalk-coordinate (1+ i) ell pos limit)))))
 :hints (("Goal" :use (ts-rwalk-index-width (:instance ts-rwalk-whole-layout (idx i))
      (:instance ts-rwalk-numeric-successor (pc (ts-rwalk-site i)) (age (ts-rwalk-age i)) (row (ts-rwalk-row i))))
   :in-theory (union-theories '(ts-rwalk-coordinate ts-rwalk-domain ts-rwalk-flat-step ts-rwalk-step acl2::loghead-identity)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (include-book "std/lists/nth" :dir :system))
(local (defun ts-rwalk-count (n) (if (zp n) 0 (1+ (ts-rwalk-count (1- n))))))
(local (defthmd ts-rwalk-previous
 (implies (and (posp n) (<= n 14592))
    (and (natp (1- n)) (<= (1- n) 14592) (< (1- n) 14592) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp)))))
(defthmd ts-rwalk-one-rotary-entry-determines-every-clock-and-both-engine-schedules-through-cache-entry
 (implies (and (natp n) (<= n 14592) (ts-rwalk-domain ell pos limit)
       (ts-resreg-state-p (ts-rwalk-coordinate 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-rwalk-coordinate n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-rwalk-count n) :in-theory (union-theories '((:induction ts-rwalk-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-rwalk-previous
       (:instance ts-rwalk-every-rotary-clock-has-the-next-reference-instruction-coordinate (i (1- n)))
       (:instance ts-rwalk-each-live-rotary-clock-advances-the-controller-and-preserves-its-engine-and-register-invariants
         (s (ts-rwalk-coordinate (1- n) ell pos limit)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))


(defthmd ts-rwalk-all-14592-clocks-reach-the-key-value-cache-copy
 (implies (and (ts-rwalk-domain ell pos limit)
    (ts-resreg-state-p (list 1 0 22 0 0 0 0 ell pos limit) (nth 0 pins) prior)
    (ts-nc-live-window-p 14592 pins prior))
  (ts-resreg-state-p (list 1 0 38 0 0 0 0 ell pos limit) (nth 14592 pins) (ts-mp-state-at 14592 pins prior)))
 :hints (("Goal" :use ((:instance ts-rwalk-one-rotary-entry-determines-every-clock-and-both-engine-schedules-through-cache-entry (n 14592)))
  :in-theory (union-theories '(ts-rwalk-coordinate ts-rwalk-point (:e ts-rwalk-site) (:e ts-rwalk-age) (:e ts-rwalk-row)
   (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rr-scalar-sites (b)
 (if b '(22 24 25 27 28 29 30 32 33 35 36 37) '(22 23 24 26 28 29 30 31 32 34 36 37)))
(defun ts-rr-scalar (b next) (ts-norm-a (if b "b_q" "c_q") next))
(defun ts-rr-guard (b) (m5d-vg-all (list (ts-gm-sites (ts-rr-scalar-sites b)) (ts-head-clock-sized 64 (ts-rr-scalar b nil)))))
(defun ts-rr-port (b next) (ts-qd-selected (ts-rr-guard b) (ts-rr-scalar b next)))
(ts-factor-compare (ts-rr-port t t) (ts-rr-port t nil) ts-rr-keep-b)
(ts-factor-compare (ts-rr-port nil t) (ts-rr-port nil nil) ts-rr-keep-c)
(local (defthmd ts-rr-guard-value
 (implies (and (booleanp b) (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-rr-scalar-sites b))
               (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) env)))
   (equal (svex-eval (ts-rr-guard b) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rr-guard ts-rr-scalar-sites ts-rwalk-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-rwalk-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand)
    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rr-scalar-readback
 (implies (and (booleanp b) (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-rr-scalar-sites b))
               (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) env)))
   (equal (svex-eval (ts-rr-scalar b t) env) (svex-eval (ts-rr-scalar b nil) env)))
 :hints (("Goal" :use (ts-rr-keep-b ts-rr-keep-c ts-rr-guard-value
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rr-guard b)) (rhs (ts-rr-scalar b t)))
    (:instance ts-probability-true-guard-selects-the-expression (en (ts-rr-guard b)) (rhs (ts-rr-scalar b nil))))
  :cases (b) :in-theory (union-theories '(ts-rr-port ts-qd-selected booleanp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rr-other-rotary-instructions-preserve-the-selected-scalar
 (let ((env (ts-qn-env p prior)))
 (implies (and (booleanp b) (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) (ts-rr-scalar-sites b))
               (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) env)))
   (equal (svex-eval (ts-rr-scalar b nil) (ts-factor-rising-env p q prior)) (svex-eval (ts-rr-scalar b nil) env))))
 :hints (("Goal" :use ((:instance ts-rr-scalar-readback (env (ts-qn-env p prior)))
    (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path (cons "core" (if b "b_q" "c_q")))))
   :in-theory (union-theories '(ts-rr-scalar ts-norm-a (:e cons) (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
