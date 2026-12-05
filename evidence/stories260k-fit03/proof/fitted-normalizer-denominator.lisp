; Compose the fitted clear, 64 physical RAM reads, accumulation, scaling and integer square root.
(in-package "SV")
(include-book "fitted-activation-square-scan" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The sum stores 48 result bits. At PC 59 the old operand must be numerically defined.
(defun ts-clear-simple (next) (ts-launch-word 48 '("core" . "simple_value") next))
(defun ts-clear-enable (age)
 (m5d-vg-all (list (ts-gm-clock '(2 59 90) age)
                   (if (equal age 2) (svex-call 'bitor (list (ts-gm-sites '(2 90)) (ts-head-clock-sized 48 (ts-rms-ss t nil)))) (m5d-vg-test '=== (ts-clear-simple nil) 0)))))
(defun ts-clear-transfer (age)
 (ts-qd-selected (ts-clear-enable age) (if (equal age 7) (ts-rms-ss nil t) (ts-clear-simple t))))
(ts-factor-compare (ts-clear-transfer 2) (ts-sscan-zero) ts-clear-edge-2)
(ts-factor-compare (ts-clear-transfer 3) (ts-sscan-zero) ts-clear-edge-3)
(ts-factor-compare (ts-clear-transfer 4) (ts-sscan-zero) ts-clear-edge-4)
(ts-factor-compare (ts-clear-transfer 5) (ts-sscan-zero) ts-clear-edge-5)
(ts-factor-compare (ts-clear-transfer 6) (ts-sscan-zero) ts-clear-edge-6)
(ts-factor-compare (ts-clear-transfer 7) (ts-sscan-zero) ts-clear-edge-7)
(local (defthmd ts-clear-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-clear-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-clear-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-clear-known-equality ts-clear-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-clear-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthm ts-clear-size-test-values
 (or (equal (svex-eval (ts-head-clock-sized 48 (ts-rms-ss t nil)) env) -1)
     (equal (svex-eval (ts-head-clock-sized 48 (ts-rms-ss t nil)) env) 0))
 :rule-classes nil
 :hints (("Goal" :in-theory (union-theories '(ts-head-clock-sized ts-head-clock-eval-constant-test (:e integerp) (:e equal)) (theory 'minimal-theory))))))
(defun ts-clear-ready (age pc env)
 (if (equal age 2) (or (member-equal pc '(2 90)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-clear-simple nil) env) 0)))
(local (defthmd ts-clear-valid-clock-enables-transfer
 (implies (and (member-equal pc '(2 59 90)) (natp age) (ts-factor-clock-p pc age env) (ts-clear-ready age pc env))
     (equal (svex-eval (ts-clear-enable age) env) 1))
 :hints (("Goal" :use (ts-clear-size-test-values (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs '(2 59 90))))
    :cases ((equal age 2))
    :in-theory (union-theories '(ts-clear-enable ts-clear-ready ts-clear-sites-equality ts-clear-known-equality ts-clear-eval-bitor
      ts-clear-bitand ts-factor-clock-p ts-product-clock-defined-size-makes-the-test-true
      m5d-vg-all ts-row-eval-of-integer member-equal (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitor) (:e 4vec-bitand)
      endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defmacro ts-clear-register-step (age checked name)
 `(local (defthmd ,name
    (implies (and (member-equal pc '(2 59 90)) (ts-factor-clock-p pc ,age (ts-qn-env p prior))
              (ts-qn-bits-p p) (ts-clear-ready ,age pc (ts-qn-env p prior)))
       (equal (svex-eval ,(if (= age 7) '(ts-rms-ss nil nil) '(ts-clear-simple nil)) (ts-factor-rising-env p q prior)) 0))
    :hints (("Goal" :use ((:instance ,checked (env (ts-qn-env p prior)))
        (:instance ts-clear-valid-clock-enables-transfer (age ,age) (env (ts-qn-env p prior)))
        (:instance ts-probability-true-guard-selects-the-expression (en (ts-clear-enable ,age))
             (rhs ,(if (= age 7) '(ts-rms-ss nil t) '(ts-clear-simple t))) (env (ts-qn-env p prior))))
      :in-theory (union-theories '(ts-clear-transfer ts-qd-selected ts-sscan-zero ts-clear-simple ts-rms-ss
        ts-rad-a-physical-state-word-follows-one-clock ts-row-eval-of-integer (:e ts-head-weight-path-compatible-p)
        (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-clear-register-step 2 ts-clear-edge-2 ts-clear-step-2)
(ts-clear-register-step 3 ts-clear-edge-3 ts-clear-step-3)
(ts-clear-register-step 4 ts-clear-edge-4 ts-clear-step-4)
(ts-clear-register-step 5 ts-clear-edge-5 ts-clear-step-5)
(ts-clear-register-step 6 ts-clear-edge-6 ts-clear-step-6)
(ts-clear-register-step 7 ts-clear-edge-7 ts-clear-step-7)

; Follow zero across issue, four hold clocks and writeback.
(local (defun ts-clear-count (n) (if (zp n) 0 (1+ (ts-clear-count (1- n))))))
(local (defthmd ts-clear-window-clock
 (implies (and (natp n) (natp i) (< i n) (ts-ssm-window-p n pc pins prior))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :induct (ts-clear-count n) :in-theory (union-theories '((:induction ts-clear-count) ts-ssm-window-p natp zp) (theory 'minimal-theory)))
         ("Subgoal *1/2" :cases ((equal i (1- n))) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-clear-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-clear-following-environment
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-clear-next-index-arithmetic) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defmacro ts-clear-index (age checked name)
 `(local (defthmd ,name
   (implies (and (member-equal pc '(2 59 90)) (ts-ssm-window-p 8 pc pins prior)
                (ts-clear-ready ,age pc (ts-mp-env-at ,age pins prior)))
      (equal (svex-eval ,(if (= age 7) '(ts-rms-ss nil nil) '(ts-clear-simple nil)) (ts-mp-env-at ,(1+ age) pins prior)) 0))
   :hints (("Goal" :use ((:instance ,checked (p (nth ,age pins)) (q (nth ,(1+ age) pins)) (prior (ts-mp-state-at ,age pins prior)))
              (:instance ts-clear-window-clock (n 8) (i ,age)) (:instance ts-clear-following-environment (i ,age)))
    :in-theory (union-theories '(ts-mp-env-at (:e natp) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))))
(ts-clear-index 2 ts-clear-step-2 ts-clear-index-2)
(ts-clear-index 3 ts-clear-step-3 ts-clear-index-3)
(ts-clear-index 4 ts-clear-step-4 ts-clear-index-4)
(ts-clear-index 5 ts-clear-step-5 ts-clear-index-5)
(ts-clear-index 6 ts-clear-step-6 ts-clear-index-6)
(ts-clear-index 7 ts-clear-step-7 ts-clear-index-7)
(local (defthmd ts-clear-physical-sum
 (equal (svex-eval (ts-rms-ss nil nil) (ts-qn-env p prior)) (ts-sscan-ss prior))
 :hints (("Goal" :in-theory (union-theories '(ts-sscan-ss ts-rms-ss ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-clear-the-fitted-eight-clock-instruction-writes-zero-to-the-sum
 (implies (and (member-equal pc '(2 59 90)) (ts-ssm-window-p 8 pc pins prior)
               (or (member-equal pc '(2 90)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)))))
   (equal (ts-sscan-ss (ts-mp-state-at 8 pins prior)) 0))
 :hints (("Goal" :use (ts-clear-index-2 ts-clear-index-3 ts-clear-index-4 ts-clear-index-5 ts-clear-index-6 ts-clear-index-7)
    :in-theory (union-theories '(ts-clear-ready ts-mp-env-at ts-clear-physical-sum (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Relate physical cell values to the signed list consumed by the transformer reference program.
(defun ts-clear-signed-words (words)
 (if (endp words) nil (cons (logext 16 (car words)) (ts-clear-signed-words (cdr words)))))
(local (defthmd ts-clear-mac-is-multiply-add
 (equal (acl2::s14-m1-op :mac a b c) (+ a (* b c)))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value)))))
(local (defthmd ts-clear-words-are-a16
 (acl2::s14-a16-listp (ts-clear-signed-words words))
 :hints (("Goal" :induct (ts-clear-signed-words words) :in-theory (enable acl2::s14-a16-listp ts-clear-signed-words)))))
(local (defthmd ts-clear-image-length
 (implies (natp n) (equal (len (ts-clear-signed-words (ts-sscan-vector n prior))) n))
 :hints (("Goal" :induct (ts-sscan-vector n prior) :in-theory (enable ts-clear-signed-words ts-sscan-vector len natp)))))
(local (defun ts-clear-reference-induct (words sum)
 (if (endp words) sum (ts-clear-reference-induct (cdr words) (+ sum (ts-sscan-square (car words)))))))
(defthmd ts-clear-the-physical-square-sum-equals-the-reference-scan
 (implies (integerp sum)
 (equal (acl2::s14-rms-scan (ts-clear-signed-words words) sum) (+ sum (ts-sscan-sum-of-squares words))))
 :hints (("Goal" :induct (ts-clear-reference-induct words sum)
     :in-theory (union-theories '((:induction ts-clear-reference-induct) ts-clear-signed-words
        ts-sscan-square ts-sscan-sum-of-squares ts-clear-mac-is-multiply-add acl2::s14-rms-scan
        acl2::associativity-of-+ acl2::unicity-of-0 fix endp (:t logext) car-cons cdr-cons
        (:e equal) (:e consp) (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory)))))
(defun ts-clear-xs (prior) (ts-clear-signed-words (ts-sscan-vector 64 prior)))
(local (defthmd ts-clear-sum-bound
 (implies (acl2::s14-integer-between ss 0 68719476736) (unsigned-byte-p 37 ss))
 :hints (("Goal" :in-theory (enable acl2::s14-integer-between unsigned-byte-p integer-range-p)))))
(local (defthmd ts-clear-reference-ranges
 (let* ((xs (ts-clear-xs prior)) (ss (acl2::s14-rms-scan xs 0)))
   (and (acl2::s14-a16-listp xs) (equal (len xs) 64) (unsigned-byte-p 37 ss)
        (equal ss (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior)))))
 :hints (("Goal" :use ((:instance acl2::s14-m1-rms-64-products-and-radicand-fit (acl2::xs (ts-clear-xs prior)))
      (:instance ts-clear-the-physical-square-sum-equals-the-reference-scan (words (ts-sscan-vector 64 prior)) (sum 0))
      (:instance ts-clear-sum-bound (ss (acl2::s14-rms-scan (ts-clear-xs prior) 0))))
   :in-theory (union-theories '(ts-clear-xs ts-clear-words-are-a16 ts-clear-image-length acl2::unicity-of-0 fix (:t ts-sscan-sum-of-squares)
      (:e integerp) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-clear-den-word
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-clear-scale-window
 (implies (and (member-equal pc (ts-rms-sites t)) (ts-ssm-window-p 8 pc pins prior) (unsigned-byte-p 37 (ts-sscan-ss prior)))
   (equal (ts-rad-value read (ts-mp-state-at 8 pins prior)) (acl2::s14-m1-op :mac 10737 (ts-sscan-ss prior) 256)))
 :hints (("Goal" :use (ts-ssm-scaling-writes-the-exact-root-radicand
          (:instance ts-clear-den-word (prior (ts-mp-state-at 8 pins prior)) (pin (nth 8 pins)))
          (:instance ts-clear-den-word (prior (ts-mp-state-at 8 pins prior)) (pin read)))
    :expand ((ts-mp-state-at 0 pins prior))
    :in-theory (union-theories '(ts-rad-value ts-mp-env-at ts-ssm-entry-ss ts-clear-physical-sum ts-clear-mac-is-multiply-add
      (:e zp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

; Join the clear, the ordered scan and the two final instructions across physical register states.
(local (defthmd ts-clear-each-site-preserves-ram
 (implies (member-equal pc '(2 59 90)) (member-equal pc *ts-sscan-sites*))
 :hints (("Goal" :in-theory (enable member-equal)))))
(defthmd ts-clear-clocks-preserve-each-cell
 (implies (and (member-equal pc '(2 59 90)) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-clear-count n) :in-theory (union-theories '((:induction ts-clear-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-clear-each-site-preserves-ram
     (:instance ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))))
 ))
(local (defthmd ts-clear-first-index-bounds
 (implies (and (posp n) (<= n 64))
  (and (unsigned-byte-p 6 (- 64 n)) (natp (1- n)) (<= (1- n) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(defthmd ts-clear-clocks-preserve-the-original-activation-vector
 (implies (and (natp n) (<= n 64) (member-equal pc '(2 59 90)) (ts-ssm-window-p 8 pc pins prior))
    (equal (ts-sscan-vector n (ts-mp-state-at 8 pins prior)) (ts-sscan-vector n prior)))
 :hints (("Goal" :induct (ts-clear-count n) :in-theory (union-theories '((:induction ts-clear-count) ts-sscan-vector
     ts-clear-first-index-bounds ts-clear-clocks-preserve-each-cell zp natp posp)
     (theory 'minimal-theory)))))
(defun ts-clear-scan-end (clear chunks prior) (ts-sscan-finish 64 chunks (ts-mp-state-at 8 clear prior)))
(defun ts-clear-root-entry (clear chunks scale prior) (ts-mp-state-at 8 scale (ts-clear-scan-end clear chunks prior)))
(defun ts-clear-windows-p (pc clear chunks scale prior)
 (let* ((start (ts-mp-state-at 8 clear prior)) (done (ts-clear-scan-end clear chunks prior)))
  (and (member-equal pc '(2 59 90)) (equal (len clear) 8) (equal (len scale) 8)
       (ts-ssm-window-p 8 pc clear prior)
       (or (member-equal pc '(2 90)) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 clear prior))))
       (ts-sscan-aligned-p 64 (1+ pc) chunks start)
       (ts-ssm-window-p 8 (+ 2 pc) scale done))))
(local (defthmd ts-clear-the-three-adjacent-instructions-have-the-right-family
 (implies (member-equal pc '(2 59 90))
   (and (member-equal (+ 1 pc) (ts-rms-sites nil)) (member-equal (+ 2 pc) (ts-rms-sites t))))
 :hints (("Goal" :in-theory (enable member-equal ts-rms-sites)))))
(defthmd ts-clear-the-complete-scan-produces-the-reference-radicand-from-entry-ram
 (implies (and (ts-clear-windows-p pc clear chunks scale prior) (ts-sscan-defined-p (ts-sscan-vector 64 prior)))
   (equal (ts-rad-value read (ts-clear-root-entry clear chunks scale prior))
          (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan (ts-clear-xs prior) 0) 256)))
 :hints (("Goal" :use (ts-clear-the-three-adjacent-instructions-have-the-right-family
     ts-clear-reference-ranges
     (:instance ts-clear-the-fitted-eight-clock-instruction-writes-zero-to-the-sum (pins clear))
     (:instance ts-clear-clocks-preserve-the-original-activation-vector (n 64) (pins clear))
     (:instance ts-sscan-all-sixty-four-rows-compute-the-entry-ram-sum-of-squares (pc (1+ pc)) (prior (ts-mp-state-at 8 clear prior)))
     (:instance ts-clear-scale-window (pc (+ 2 pc)) (pins scale) (prior (ts-clear-scan-end clear chunks prior))))
    :in-theory (union-theories '(ts-clear-windows-p ts-clear-root-entry ts-clear-scan-end (:e natp) (:e <) (:e equal))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-clear-the-fitted-normalizer-computes-its-positive-denominator-from-the-original-64-activations
 (let* ((start (ts-clear-root-entry clear chunks scale prior))
        (pins (ts-rad-window-pins read hold issue digits terminal held store))
        (xs (ts-clear-xs prior)) (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (word (ts-rad-value next (ts-row-replay pins start))))
 (implies (and (ts-clear-windows-p pc clear chunks scale prior) (ts-sscan-defined-p (ts-sscan-vector 64 prior))
       (ts-rc-site-p (+ 3 pc) ell pos limit) (equal (len digits) 22) (equal (len held) 101)
       (ts-clearing-clock-pins-p pins start) (ts-rc-aligned-p (+ 3 pc) 0 ell pos limit read start))
   (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word))))
 :hints (("Goal" :use (ts-clear-the-complete-scan-produces-the-reference-radicand-from-entry-ram ts-clear-reference-ranges
      (:instance ts-rc-a-reached-normalizer-produces-its-positive-model-denominator (pc (+ 3 pc))
       (xs (ts-clear-xs prior)) (prior (ts-clear-root-entry clear chunks scale prior))))
      :in-theory (union-theories '((:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
