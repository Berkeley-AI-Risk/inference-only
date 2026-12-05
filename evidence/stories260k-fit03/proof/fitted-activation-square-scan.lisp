; Sum the 64 signed activations in the physical entry RAM of a reached RMS scan.
(in-package "SV")
(include-book "fitted-rms-accumulation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Authenticate the X RAM write enable and the physical slice retained at every probe.
(defun ts-sscan-zero () 0)
(defconst *ts-sscan-sites* '(2 3 4 5 59 60 61 62 90 91 92 93))
(defun ts-sscan-write-selector () (ts-head-activation-argument 1 (ts-x-storage t)))
(defun ts-sscan-enable () (ts-head-activation-argument 0 (ts-sscan-write-selector)))
(defun ts-sscan-guarded-enable () (ts-qd-selected (ts-gm-sites *ts-sscan-sites*) (ts-sscan-enable)))
(ts-factor-compare (ts-sscan-guarded-enable) (ts-sscan-zero) ts-sscan-the-four-instructions-at-each-site-disable-activation-writes)

(local (defthmd ts-sscan-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-sscan-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-sscan-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-sscan-known-equality ts-sscan-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))

(local (defthmd ts-sscan-disabled-write
 (implies (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-sscan-sites*) (equal (svex-eval (ts-sscan-enable) env) 0))
 :hints (("Goal" :use (ts-sscan-the-four-instructions-at-each-site-disable-activation-writes
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-sites *ts-sscan-sites*)) (rhs (ts-sscan-enable))))
  :in-theory (union-theories '(ts-sscan-guarded-enable ts-sscan-zero ts-sscan-sites-equality ts-row-eval-of-integer
      ts-qd-selected (:e integer-listp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defun ts-sscan-write-payload () (ts-head-activation-argument 1 (ts-sscan-write-selector)))
(defun ts-sscan-write-form ()
 (svex-call 'concat (list 16384 (svex-call '?* (list (ts-sscan-enable) (ts-sscan-write-payload) (ts-x-storage nil))) 0)))
(local (defthmd ts-sscan-physical-write-shape
 (equal (svex-eval (ts-x-storage t) env) (svex-eval (ts-sscan-write-form) env))
 :hints (("Goal" :in-theory (union-theories '((:e ts-x-storage) (:e ts-sscan-write-form) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sscan-inactive-write-selects-storage
 (implies (equal (svex-eval form env) 0)
   (equal (svex-eval (svex-call '?* (list form yes no)) env) (svex-eval no env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 4vec-? 3vec-?*)))))
(local (defthmd ts-sscan-ram-frame
 (implies (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-sscan-sites*)
     (equal (svex-eval (ts-x-storage t) env) (4vec-concat 16384 (svex-eval (ts-x-storage nil) env) 0)))
 :hints (("Goal" :use (ts-sscan-physical-write-shape ts-sscan-disabled-write)
    :in-theory (union-theories '(ts-sscan-write-form ts-sscan-inactive-write-selects-storage ts-row-eval-constant-width-concat
      ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sscan-memory-binding
 (equal (svex-eval (ts-x-storage nil) (ts-qn-env p prior))
        (svex-env-lookup (s14-public-register-key '("core" "x_mem_x_mem_0_0_s" . "ram_MEM")) prior))
 :hints (("Goal" :in-theory (union-theories '(ts-x-storage ts-qn-env ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 6 probe)
          (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-sscan-sites*))
     (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-sscan-ram-frame (env (ts-qn-env p prior)))
        (:instance ts-row-state-form-denotes-actual-observed-clock (name '("core" "x_mem_x_mem_0_0_s" . "ram_MEM"))
             (rst (car p)) (rx (cadr p)))
        (:instance ts-head-activation-column-ignores-framing (column probe) (word (svex-eval (ts-x-storage nil) (ts-qn-env p prior))))
        ts-sscan-memory-binding)
   :in-theory (union-theories '(ts-x-word ts-x-storage ts-qn-env ts-qn-bits-p ts-row-state-after car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Carry the initial activation vector unchanged across every eight-clock accumulation.
(local (defthmd ts-sscan-every-accumulation-site-preserves-ram
 (implies (member-equal pc (ts-rms-sites nil)) (member-equal pc *ts-sscan-sites*))
 :hints (("Goal" :in-theory (enable ts-rms-sites member-equal)))))
(defun ts-sscan-ss (prior)
 (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "ss_q")) prior) 0))
(local (defthmd ts-sscan-physical-ss
 (equal (svex-eval (ts-rms-ss nil nil) (ts-qn-env p prior)) (ts-sscan-ss prior))
 :hints (("Goal" :in-theory (union-theories '(ts-sscan-ss ts-rms-ss ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defund ts-sscan-row (pins prior) (svex-eval (ts-gain-row) (ts-mp-env-at 0 pins prior)))
(local (defthmd ts-sscan-zero-index (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(defthmd ts-sscan-one-row-adds-its-cell-to-the-physical-sum
 (let ((x (logext 16 (ts-x-word row prior))))
  (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior)
                (equal (ts-sscan-row pins prior) row) (unsigned-byte-p 6 row)
                (unsigned-byte-p 16 (ts-x-word row prior)) (unsigned-byte-p 37 (ts-sscan-ss prior)))
    (equal (ts-sscan-ss (ts-mp-state-at 8 pins prior)) (+ (ts-sscan-ss prior) (* x x)))))
 :hints (("Goal" :use (ts-ssx-an-eight-clock-accumulation-adds-the-square-of-the-addressed-activation)
  :in-theory (union-theories '(ts-sscan-row ts-ssm-entry-ss ts-mp-env-at ts-sscan-physical-ss ts-sscan-zero-index)
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defun ts-sscan-count (n) (if (zp n) 0 (1+ (ts-sscan-count (1- n))))))
(defthmd ts-sscan-accumulation-clocks-preserve-every-entry-cell
 (implies (and (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-sscan-count n) :in-theory (union-theories '((:induction ts-sscan-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-sscan-every-accumulation-site-preserves-ram
     (:instance ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))))
 ))
(defun ts-sscan-vector (n prior)
 (if (zp n) nil (cons (ts-x-word (- 64 n) prior) (ts-sscan-vector (1- n) prior))))
(local (defthmd ts-sscan-first-index-bounds
 (implies (and (posp n) (<= n 64))
  (and (unsigned-byte-p 6 (- 64 n)) (natp (1- n)) (<= (1- n) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(defthmd ts-sscan-one-accumulation-preserves-the-rest-of-the-activation-vector
 (implies (and (natp n) (<= n 64) (member-equal pc (ts-rms-sites nil)) (ts-ssm-window-p 8 pc pins prior))
    (equal (ts-sscan-vector n (ts-mp-state-at 8 pins prior)) (ts-sscan-vector n prior)))
 :hints (("Goal" :induct (ts-sscan-count n) :in-theory (union-theories '((:induction ts-sscan-count) ts-sscan-vector
     ts-sscan-first-index-bounds ts-sscan-accumulation-clocks-preserve-every-entry-cell zp natp posp)
     (theory 'minimal-theory)))))

; Every partial sum satisfies the 37-bit bound, including 64 copies of -32768.
(defun ts-sscan-finish (n chunks prior)
 (if (zp n) prior (ts-sscan-finish (1- n) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
(defun ts-sscan-aligned-p (n pc chunks prior)
 (if (zp n) (endp chunks)
   (let ((pins (car chunks)))
    (and (consp chunks) (equal (len pins) 8) (ts-ssm-window-p 8 pc pins prior)
         (equal (ts-sscan-row pins prior) (- 64 n))
         (ts-sscan-aligned-p (1- n) pc (cdr chunks) (ts-mp-state-at 8 pins prior))))))
(defun ts-sscan-defined-p (xs)
 (if (endp xs) t (and (unsigned-byte-p 16 (car xs)) (ts-sscan-defined-p (cdr xs)))))
(defun ts-sscan-square (word) (let ((x (logext 16 word))) (* x x)))
(defun ts-sscan-sum-of-squares (xs)
 (if (endp xs) 0 (+ (ts-sscan-square (car xs)) (ts-sscan-sum-of-squares (cdr xs)))))
(local (fgl::def-fgl-thm ts-sscan-square-bound
 (let ((x (logext 16 w))) (and (natp (* x x)) (<= (* x x) 1073741824)))
 :rule-classes nil))
(defun ts-sscan-sum-in-range (n ss)
 (and (natp ss) (<= ss (* 1073741824 (- 64 n)))))
(local (defthmd ts-sscan-sum-fits-the-hardware-and-the-next-step
 (implies (and (posp n) (<= n 64) (ts-sscan-sum-in-range n ss))
   (and (unsigned-byte-p 37 ss) (ts-sscan-sum-in-range (1- n) (+ ss (ts-sscan-square w)))))
 :hints (("Goal" :use (ts-sscan-square-bound) :in-theory (enable unsigned-byte-p integer-range-p ts-sscan-sum-in-range
      ts-sscan-square natp posp) :do-not-induct t))))
(local (defthmd ts-sscan-advance-one-row
 (let* ((pins (car chunks)) (next (ts-mp-state-at 8 pins prior)) (words (ts-sscan-vector n prior)))
  (implies (and (posp n) (<= n 64) (member-equal pc (ts-rms-sites nil)) (ts-sscan-aligned-p n pc chunks prior)
                (ts-sscan-defined-p words) (ts-sscan-sum-in-range n (ts-sscan-ss prior)))
    (and (equal (ts-sscan-ss next) (+ (ts-sscan-ss prior) (ts-sscan-square (car words))))
         (equal (ts-sscan-vector (1- n) next) (cdr words))
         (ts-sscan-defined-p (ts-sscan-vector (1- n) next))
         (ts-sscan-aligned-p (1- n) pc (cdr chunks) next)
         (ts-sscan-sum-in-range (1- n) (ts-sscan-ss next)))))
 :hints (("Goal" :expand ((ts-sscan-aligned-p n pc chunks prior) (ts-sscan-vector n prior))
   :use (ts-sscan-first-index-bounds
     (:instance ts-sscan-one-row-adds-its-cell-to-the-physical-sum (pins (car chunks)) (row (- 64 n)))
     (:instance ts-sscan-sum-fits-the-hardware-and-the-next-step (ss (ts-sscan-ss prior)) (w (ts-x-word (- 64 n) prior)))
     (:instance ts-sscan-one-accumulation-preserves-the-rest-of-the-activation-vector (n (1- n)) (pins (car chunks))))
    :in-theory (union-theories '(ts-sscan-square ts-sscan-defined-p zp posp natp endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sscan-the-traversal-adds-the-squares-of-the-original-ram-words
 (implies (and (natp n) (<= n 64) (member-equal pc (ts-rms-sites nil)) (ts-sscan-aligned-p n pc chunks prior)
               (ts-sscan-defined-p (ts-sscan-vector n prior)) (ts-sscan-sum-in-range n (ts-sscan-ss prior)))
   (equal (ts-sscan-ss (ts-sscan-finish n chunks prior))
          (+ (ts-sscan-ss prior) (ts-sscan-sum-of-squares (ts-sscan-vector n prior)))))
 :hints (("Goal" :induct (ts-sscan-finish n chunks prior)
    :in-theory (union-theories '((:induction ts-sscan-finish) ts-sscan-finish zp natp)
         (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-sscan-advance-one-row ts-sscan-first-index-bounds)
     :expand ((ts-sscan-finish n chunks prior) (:free (a d) (ts-sscan-sum-of-squares (cons a d))))
     :in-theory (union-theories '(zp posp natp endp ts-sscan-vector ts-sscan-square (:t logext)
      car-cons cdr-cons acl2::associativity-of-+ (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (enable ts-sscan-finish ts-sscan-vector ts-sscan-sum-of-squares ts-sscan-sum-in-range))))
(defthmd ts-sscan-all-sixty-four-rows-compute-the-entry-ram-sum-of-squares
 (implies (and (member-equal pc (ts-rms-sites nil)) (ts-sscan-aligned-p 64 pc chunks prior)
               (ts-sscan-defined-p (ts-sscan-vector 64 prior)) (equal (ts-sscan-ss prior) 0))
   (equal (ts-sscan-ss (ts-sscan-finish 64 chunks prior)) (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior))))
 :hints (("Goal" :use ((:instance ts-sscan-the-traversal-adds-the-squares-of-the-original-ram-words (n 64)))
   :in-theory (union-theories '((:e ts-sscan-sum-in-range) (:e natp) (:e <) acl2::unicity-of-0 fix
       (:t ts-sscan-sum-of-squares) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
