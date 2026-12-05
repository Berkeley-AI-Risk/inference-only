; Initialize and saturate query, key and value cells through the mapped arithmetic pipeline.
(in-package "SV")
(include-book "fitted-trained-query-key-value-projection-retirements" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-qs-clip-p (pc) (member-equal pc '(13 17 21)))
(defun ts-qs-sites-p (pc) (member-equal pc '(10 13 14 17 18 21)))
(defun ts-qs-kind (pc) (if (ts-qs-clip-p pc) 70 67))
(defun ts-qs-guard (pc age)
 (if (ts-qs-clip-p pc) (ts-ps-clip-guard pc age) (ts-ps-clear-guard pc age)))
(defun ts-qs-port (pc age actual)
 (ts-qd-selected (ts-qs-guard pc age) (ts-fc-output (ts-qs-kind pc) age actual)))
(ts-factor-compare (ts-qs-port 10 2 t) (ts-qs-port 10 2 nil) ts-qs-instruction-10-at-2)
(ts-factor-compare (ts-qs-port 10 3 t) (ts-qs-port 10 3 nil) ts-qs-instruction-10-at-3)
(ts-factor-compare (ts-qs-port 10 4 t) (ts-qs-port 10 4 nil) ts-qs-instruction-10-at-4)
(ts-factor-compare (ts-qs-port 10 5 t) (ts-qs-port 10 5 nil) ts-qs-instruction-10-at-5)
(ts-factor-compare (ts-qs-port 10 6 t) (ts-qs-port 10 6 nil) ts-qs-instruction-10-at-6)
(ts-factor-compare (ts-qs-port 10 7 t) (ts-qs-port 10 7 nil) ts-qs-instruction-10-at-7)
(ts-factor-compare (ts-qs-port 13 0 t) (ts-qs-port 13 0 nil) ts-qs-instruction-13-at-0)
(ts-factor-compare (ts-qs-port 13 1 t) (ts-qs-port 13 1 nil) ts-qs-instruction-13-at-1)
(ts-factor-compare (ts-qs-port 13 2 t) (ts-qs-port 13 2 nil) ts-qs-instruction-13-at-2)
(ts-factor-compare (ts-qs-port 13 3 t) (ts-qs-port 13 3 nil) ts-qs-instruction-13-at-3)
(ts-factor-compare (ts-qs-port 13 4 t) (ts-qs-port 13 4 nil) ts-qs-instruction-13-at-4)
(ts-factor-compare (ts-qs-port 13 5 t) (ts-qs-port 13 5 nil) ts-qs-instruction-13-at-5)
(ts-factor-compare (ts-qs-port 13 6 t) (ts-qs-port 13 6 nil) ts-qs-instruction-13-at-6)
(ts-factor-compare (ts-qs-port 13 7 t) (ts-qs-port 13 7 nil) ts-qs-instruction-13-at-7)
(ts-factor-compare (ts-qs-port 14 2 t) (ts-qs-port 14 2 nil) ts-qs-instruction-14-at-2)
(ts-factor-compare (ts-qs-port 14 3 t) (ts-qs-port 14 3 nil) ts-qs-instruction-14-at-3)
(ts-factor-compare (ts-qs-port 14 4 t) (ts-qs-port 14 4 nil) ts-qs-instruction-14-at-4)
(ts-factor-compare (ts-qs-port 14 5 t) (ts-qs-port 14 5 nil) ts-qs-instruction-14-at-5)
(ts-factor-compare (ts-qs-port 14 6 t) (ts-qs-port 14 6 nil) ts-qs-instruction-14-at-6)
(ts-factor-compare (ts-qs-port 14 7 t) (ts-qs-port 14 7 nil) ts-qs-instruction-14-at-7)
(ts-factor-compare (ts-qs-port 17 0 t) (ts-qs-port 17 0 nil) ts-qs-instruction-17-at-0)
(ts-factor-compare (ts-qs-port 17 1 t) (ts-qs-port 17 1 nil) ts-qs-instruction-17-at-1)
(ts-factor-compare (ts-qs-port 17 2 t) (ts-qs-port 17 2 nil) ts-qs-instruction-17-at-2)
(ts-factor-compare (ts-qs-port 17 3 t) (ts-qs-port 17 3 nil) ts-qs-instruction-17-at-3)
(ts-factor-compare (ts-qs-port 17 4 t) (ts-qs-port 17 4 nil) ts-qs-instruction-17-at-4)
(ts-factor-compare (ts-qs-port 17 5 t) (ts-qs-port 17 5 nil) ts-qs-instruction-17-at-5)
(ts-factor-compare (ts-qs-port 17 6 t) (ts-qs-port 17 6 nil) ts-qs-instruction-17-at-6)
(ts-factor-compare (ts-qs-port 17 7 t) (ts-qs-port 17 7 nil) ts-qs-instruction-17-at-7)
(ts-factor-compare (ts-qs-port 18 2 t) (ts-qs-port 18 2 nil) ts-qs-instruction-18-at-2)
(ts-factor-compare (ts-qs-port 18 3 t) (ts-qs-port 18 3 nil) ts-qs-instruction-18-at-3)
(ts-factor-compare (ts-qs-port 18 4 t) (ts-qs-port 18 4 nil) ts-qs-instruction-18-at-4)
(ts-factor-compare (ts-qs-port 18 5 t) (ts-qs-port 18 5 nil) ts-qs-instruction-18-at-5)
(ts-factor-compare (ts-qs-port 18 6 t) (ts-qs-port 18 6 nil) ts-qs-instruction-18-at-6)
(ts-factor-compare (ts-qs-port 18 7 t) (ts-qs-port 18 7 nil) ts-qs-instruction-18-at-7)
(ts-factor-compare (ts-qs-port 21 0 t) (ts-qs-port 21 0 nil) ts-qs-instruction-21-at-0)
(ts-factor-compare (ts-qs-port 21 1 t) (ts-qs-port 21 1 nil) ts-qs-instruction-21-at-1)
(ts-factor-compare (ts-qs-port 21 2 t) (ts-qs-port 21 2 nil) ts-qs-instruction-21-at-2)
(ts-factor-compare (ts-qs-port 21 3 t) (ts-qs-port 21 3 nil) ts-qs-instruction-21-at-3)
(ts-factor-compare (ts-qs-port 21 4 t) (ts-qs-port 21 4 nil) ts-qs-instruction-21-at-4)
(ts-factor-compare (ts-qs-port 21 5 t) (ts-qs-port 21 5 nil) ts-qs-instruction-21-at-5)
(ts-factor-compare (ts-qs-port 21 6 t) (ts-qs-port 21 6 nil) ts-qs-instruction-21-at-6)
(ts-factor-compare (ts-qs-port 21 7 t) (ts-qs-port 21 7 nil) ts-qs-instruction-21-at-7)

(defun ts-qs-ready-p (pc age env) (and (ts-qs-sites-p pc) (ts-norm-age-p age) (ts-factor-clock-p pc age env)))
(local (defthmd ts-qs-reference-is-forty-bits
 (unsigned-byte-p 40 (ts-fc-reference pc word))
 :hints (("Goal" :in-theory (union-theories '(ts-fc-reference bitops::unsigned-byte-p-of-loghead
     (:e nfix) (:e <) (:e integerp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qs-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-qs-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-qs-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-qs-known-equality m5d-vg-all ts-qs-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qs-expected-source-establishes-the-guard
 (implies (and (ts-qs-ready-p pc age env) (or (ts-qs-clip-p pc) (not (member-equal age '(0 1))))
          (unsigned-byte-p 64 word) (equal (ts-fc-current (ts-qs-kind pc) age env) (ts-fc-expected (ts-qs-kind pc) age word)))
    (equal (svex-eval (ts-qs-guard pc age) env) 1))
 :hints (("Goal" :use ((:instance ts-qs-reference-is-forty-bits (pc (ts-qs-kind pc))))
    :in-theory (union-theories '(ts-qs-ready-p ts-qs-sites-p ts-qs-clip-p ts-qs-kind ts-norm-age-p
   ts-fc-expected ts-fc-current ts-qs-guard ts-ps-clip-guard ts-ps-clear-guard ts-ps-source ts-fc-clip-p ts-fc-source ts-fc-scalar
   ts-qs-cursor-value ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-qs-eval-bitand ts-row-eval-of-integer
   member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e integerp) (:e natp) (:e 4vec-bitand) (:e consp) (:e endp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qs-mapped-cones
 (implies (and (ts-qs-sites-p pc) (ts-norm-age-p age) (or (ts-qs-clip-p pc) (not (member-equal age '(0 1)))))
   (equal (svex-eval (ts-qs-port pc age t) env) (svex-eval (ts-qs-port pc age nil) env)))
 :hints (("Goal" :use (ts-qs-instruction-10-at-2 ts-qs-instruction-10-at-3 ts-qs-instruction-10-at-4 ts-qs-instruction-10-at-5 ts-qs-instruction-10-at-6 ts-qs-instruction-10-at-7 ts-qs-instruction-13-at-0 ts-qs-instruction-13-at-1 ts-qs-instruction-13-at-2 ts-qs-instruction-13-at-3 ts-qs-instruction-13-at-4 ts-qs-instruction-13-at-5 ts-qs-instruction-13-at-6 ts-qs-instruction-13-at-7 ts-qs-instruction-14-at-2 ts-qs-instruction-14-at-3 ts-qs-instruction-14-at-4 ts-qs-instruction-14-at-5 ts-qs-instruction-14-at-6 ts-qs-instruction-14-at-7 ts-qs-instruction-17-at-0 ts-qs-instruction-17-at-1 ts-qs-instruction-17-at-2 ts-qs-instruction-17-at-3 ts-qs-instruction-17-at-4 ts-qs-instruction-17-at-5 ts-qs-instruction-17-at-6 ts-qs-instruction-17-at-7 ts-qs-instruction-18-at-2 ts-qs-instruction-18-at-3 ts-qs-instruction-18-at-4 ts-qs-instruction-18-at-5 ts-qs-instruction-18-at-6 ts-qs-instruction-18-at-7 ts-qs-instruction-21-at-0 ts-qs-instruction-21-at-1 ts-qs-instruction-21-at-2 ts-qs-instruction-21-at-3 ts-qs-instruction-21-at-4 ts-qs-instruction-21-at-5 ts-qs-instruction-21-at-6 ts-qs-instruction-21-at-7)
    :in-theory (union-theories '(ts-qs-clip-p ts-qs-sites-p ts-norm-age-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
        (theory 'minimal-theory))))))
(local (defthmd ts-qs-local-clear-or-clip-transfer
 (implies (and (ts-qs-ready-p pc age env) (or (ts-qs-clip-p pc) (not (member-equal age '(0 1))))
      (unsigned-byte-p 64 word) (equal (ts-fc-current (ts-qs-kind pc) age env) (ts-fc-expected (ts-qs-kind pc) age word)))
   (equal (svex-eval (ts-fc-output (ts-qs-kind pc) age t) env) (svex-eval (ts-fc-output (ts-qs-kind pc) age nil) env)))
 :hints (("Goal" :use (ts-qs-expected-source-establishes-the-guard ts-qs-mapped-cones
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-qs-guard pc age)) (rhs (ts-fc-output (ts-qs-kind pc) age t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-qs-guard pc age)) (rhs (ts-fc-output (ts-qs-kind pc) age nil))))
   :in-theory (union-theories '(ts-qs-port ts-qs-ready-p ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-qs-numeric-sign
 (implies (and (posp width) (integerp (svex-eval form env)))
   (equal (svex-eval (svex-call 'signx (list width form)) env) (logext width (svex-eval form env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-sign-ext)))))
(local (defthmd ts-qs-clamp-result
 (let ((word (svex-eval (ts-fc-scalar pc t nil) env)))
   (implies (unsigned-byte-p 64 word)
     (equal (svex-eval (ts-fc-clamp pc) env) (loghead 40 (logext 16 (ts-norm-reference-word word))))))
 :hints (("Goal" :use ((:instance ts-norm-clamped-word-is-the-reference-result (form (ts-fc-scalar pc t nil)))
                       (:instance ts-norm-reference-is-sixteen-bits (word (svex-eval (ts-fc-scalar pc t nil) env))))
   :in-theory (union-theories '(ts-fc-clamp ts-rng-width-on-an-integer ts-qs-numeric-sign acl2::unsigned-byte-p-forward
       (:t logext) (:t loghead) (:e posp) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qs-data-register-after-edge
  (implies (and (member-equal name '(("core" . "b_operand") ("core" . "a_operand") ("core" . "simple_value")))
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
(defthmd ts-qs-eight-scalar-pipeline-stages
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-norm-age-p age) (ts-qs-ready-p pc age before) (unsigned-byte-p 64 word)
            (equal (ts-fc-current (ts-qs-kind pc) age before) (ts-fc-expected (ts-qs-kind pc) age word)))
    (if (equal age 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) before) (ts-fc-reference (ts-qs-kind pc) word))
        (equal (ts-fc-current (ts-qs-kind pc) (1+ age) after) (ts-fc-expected (ts-qs-kind pc) (1+ age) word)))))
 :hints (("Goal" :use ((:instance ts-qs-local-clear-or-clip-transfer (env (ts-row-edge-env rst rx prior)))
                      (:instance ts-qs-clamp-result (pc (ts-qs-kind pc)) (env (ts-row-edge-env rst rx prior))))
   :cases ((ts-qs-clip-p pc))
   :in-theory (union-theories '(ts-qs-kind ts-fc-clip-p ts-fc-output ts-fc-clip-output ts-ps-clear-output ts-fc-expected ts-fc-current ts-fc-source ts-fc-reference ts-ps-lane ts-fc-scalar
          ts-norm-output ts-norm-kind ts-norm-sides ts-norm-a ts-norm-age-p ts-qs-data-register-after-edge
          ts-row-eval-of-integer member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal) (:e integerp)
          (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-qs-count (n) (if (zp n) 0 (1+ (ts-qs-count (1- n))))))
(local (defthmd ts-qs-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-qs-count n) :in-theory (union-theories '((:induction ts-qs-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qs-index
 (implies (ts-norm-age-p i) (and (natp i) (< i 8) (not (zp (1+ i))) (equal (+ -1 1 i) i)))
 :hints (("Goal" :in-theory (enable ts-norm-age-p natp zp)))))
(local (defthmd ts-qs-one-indexed-edge
 (let ((env (ts-mp-env-at i pins prior)) (kind (ts-qs-kind pc)))
 (implies (and (ts-qs-sites-p pc) (ts-norm-age-p i) (ts-ssm-window-p 8 pc pins prior)
      (unsigned-byte-p 64 word) (equal (ts-fc-current kind i env) (ts-fc-expected kind i word)))
    (if (equal i 7) (equal (svex-eval (ts-head-score-word-form "head_score" 40) env) (ts-fc-reference kind word))
        (equal (ts-fc-current kind (1+ i) (ts-mp-env-at (1+ i) pins prior)) (ts-fc-expected kind (1+ i) word)))))
 :hints (("Goal" :use (ts-qs-index (:instance ts-qs-window-clock (n 8))
       (:instance ts-qs-eight-scalar-pipeline-stages (age i) (prior (ts-mp-state-at i pins prior))
          (rst (car (nth i pins))) (rx (cadr (nth i pins))) (next-rst (car (nth (1+ i) pins))) (next-rx (cadr (nth (1+ i) pins)))))
    :expand ((ts-mp-state-at (1+ i) pins prior))
    :in-theory (union-theories '(ts-qs-ready-p ts-mp-env-at ts-qn-env ts-qn-bits-p
       ts-head-clock-state-after-uses-the-two-pin-bits ts-qs-index natp zp (:e natp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qs-complete-pipeline
 (let ((kind (ts-qs-kind pc)))
 (implies (and (ts-qs-sites-p pc) (ts-ssm-window-p 8 pc pins prior) (unsigned-byte-p 64 word)
       (equal (ts-fc-current kind 0 (ts-mp-env-at 0 pins prior)) (ts-fc-expected kind 0 word)))
  (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) (ts-fc-reference kind word))))
 :hints (("Goal" :use ((:instance ts-qs-one-indexed-edge (i 0)) (:instance ts-qs-one-indexed-edge (i 1)) (:instance ts-qs-one-indexed-edge (i 2)) (:instance ts-qs-one-indexed-edge (i 3)) (:instance ts-qs-one-indexed-edge (i 4)) (:instance ts-qs-one-indexed-edge (i 5)) (:instance ts-qs-one-indexed-edge (i 6)) (:instance ts-qs-one-indexed-edge (i 7)))
    :in-theory (union-theories '((:e ts-norm-age-p) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-qs-operand (pc pins prior)
 (if (ts-qs-clip-p pc) (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior)) 0))
(defun ts-qs-result (pc pins prior)
 (if (ts-qs-clip-p pc) (loghead 40 (logext 16 (ts-norm-reference-word (ts-qs-operand pc pins prior)))) 0))
(local (defthmd ts-qs-boundaries
 (let ((kind (ts-qs-kind pc)) (word (ts-qs-operand pc pins prior)))
   (and (equal (ts-fc-expected kind 0 word) (ts-fc-current kind 0 (ts-mp-env-at 0 pins prior)))
        (equal (ts-fc-reference kind word) (ts-qs-result pc pins prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-qs-kind ts-qs-result ts-qs-operand ts-fc-current ts-fc-source ts-fc-expected
     ts-fc-clip-p ts-fc-reference ts-fc-scalar (:e equal) (:e member-equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-qs-store-width
 (implies (unsigned-byte-p 40 v) (equal (4vec-concat 40 v 0) v)) :rule-classes nil))
(defthmd ts-qs-query-key-and-value-initializers-and-clippers-store-the-program-result
 (implies (and (ts-qs-sites-p pc) (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 (ts-qs-operand pc pins prior)))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe)) (ts-qs-result pc pins prior) (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qs-boundaries ts-qm-nine-projection-instructions-update-only-one-row-on-the-eighth-edge
      (:instance ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin (column col) (q nil))
      (:instance ts-qs-complete-pipeline (word (ts-qs-operand pc pins prior)))
      (:instance ts-qs-reference-is-forty-bits (pc (ts-qs-kind pc)) (word (ts-qs-operand pc pins prior)))
      (:instance ts-qs-store-width (v (ts-qs-result pc pins prior))))
    :in-theory (union-theories '(ts-qm-entry-p (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
