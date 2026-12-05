; Carry the two divider fault flags and the activation lookup latch from the original clear through the trained matrix.
(in-package "SV")
(include-book "fitted-trained-matrix-division-clocks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-ff-frame-pcs* '(67 68 69 70 71 72 73 74))
(defun ts-ff-frame-live-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-ff-frame-pcs*) (ts-head-clock-sized 7 (ts-launch-observe :age))
                   (m5d-vg-test '=== (ts-control-cancel-form) 0) (m5d-vg-test '=== (ts-launch-observe :busy) 1)
                   (m5d-vg-test '=== (ts-launch-observe :fault) 0) (m5d-vg-test '=== (ts-div-flag nil nil) 0)
                   (m5d-vg-test '=== (ts-div-flag t nil) 0))))
(defun ts-ff-frame-live-port (fault)
 (ts-qd-selected (ts-ff-frame-live-guard) (ts-div-flag fault t)))
(ts-factor-compare (ts-ff-frame-live-port nil) (ts-sscan-zero) ts-ff-frame-next-zero)
(ts-factor-compare (ts-ff-frame-live-port t) (ts-sscan-zero) ts-ff-frame-next-fault)


(defun ts-ff-frame-sum-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-ff-frame-pcs*) (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-ff-frame-sum-port (next)
 (ts-qd-selected (ts-ff-frame-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-ff-frame-sum-port t) (ts-ff-frame-sum-port nil) ts-ff-frame-physical-sum-holds)
(local (defthmd ts-ff-frame-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ff-frame-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ff-frame-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ff-frame-known-equality ts-ff-frame-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-ff-frame-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ff-frame-sum-guard-on
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-ff-frame-pcs*)
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-ff-frame-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ff-frame-sum-guard ts-ff-frame-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-ff-frame-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-frame-the-two-projections-preserve-the-sum-operand-latch
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-ff-frame-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-ff-frame-physical-sum-holds ts-ff-frame-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-ff-frame-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-ff-frame-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-ff-frame-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-ff-frame-qualified-flag-guard
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-factor-clock-p pc age env) (ts-div-safe-flags-p env))
   (equal (svex-eval (ts-ff-frame-live-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ff-frame-live-guard ts-div-safe-flags-p ts-factor-clock-p ts-ff-frame-sites-equality
    ts-ff-frame-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-ff-frame-eval-bitand ts-row-eval-of-integer
    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e 4vec-bitand) (:e integer-listp) (:e integerp) (:e natp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-frame-both-next-flags-are-zero
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-factor-clock-p pc age env) (ts-div-safe-flags-p env))
   (and (equal (svex-eval (ts-div-flag nil t) env) 0) (equal (svex-eval (ts-div-flag t t) env) 0)))
 :hints (("Goal" :use (ts-ff-frame-qualified-flag-guard ts-ff-frame-next-zero ts-ff-frame-next-fault
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-ff-frame-live-guard)) (rhs (ts-div-flag nil t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-ff-frame-live-guard)) (rhs (ts-div-flag t t))))
   :in-theory (union-theories '(ts-ff-frame-live-port ts-qd-selected ts-sscan-zero ts-row-eval-of-integer (:e integerp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-frame-the-two-projections-preserve-both-zero-divider-flags
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-div-safe-flags-p (ts-qn-env p prior)))
   (ts-div-safe-flags-p (ts-factor-rising-env p q prior)))
 :hints (("Goal" :use ((:instance ts-ff-frame-both-next-flags-are-zero (env (ts-qn-env p prior)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-row-state-after ts-div-safe-flags-p
       car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ff-frame-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-ff-frame-sum (prior)
 (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "ss_operand")) prior) 0))
(defthmd ts-ff-frame-the-sum-operand-reads-only-the-starting-register
 (equal (svex-eval (ts-rms-ss t nil) (ts-qn-env p prior)) (ts-ff-frame-sum prior))
 :hints (("Goal" :use ((:instance ts-ff-frame-old-register-lookup (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-ff-frame-sum ts-rms-ss ts-launch-word s14-public-limit-term ts-add-reg
     ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e ts-head-weight-path-compatible-p) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-ff-frame-aux-p (prior) (and (ts-fp-safe-p prior) (unsigned-byte-p 48 (ts-ff-frame-sum prior))))
(local (defthmd ts-ff-frame-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-frame-the-fitted-clock-preserves-the-divider-flags-and-defined-sum-operand
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
               (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-ff-frame-aux-p prior))
    (ts-ff-frame-aux-p (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-ff-frame-the-two-projections-preserve-both-zero-divider-flags (q nil))
      (:instance ts-ff-frame-the-two-projections-preserve-the-sum-operand-latch (env (ts-qn-env p prior)))
      (:instance ts-ff-frame-follow-sum (q nil))
      (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p nil) (prior (ts-row-state-after prior p))))
   :in-theory (union-theories '(ts-ff-frame-aux-p ts-fp-the-safe-flag-predicate-reads-only-prior-registers
         ts-ff-frame-the-sum-operand-reads-only-the-starting-register ts-factor-clock-p ts-factor-rising-env
         (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-ff-frame-count (n) (if (zp n) 0 (1+ (ts-ff-frame-count (1- n))))))

(local (defthmd ts-ff-frame-clock-bound
 (implies (and (posp n) (<= n 8)) (and (natp (1- n)) (unsigned-byte-p 7 (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-ff-frame-short-instruction
 (implies (and (natp n) (<= n 8) (member-equal pc *ts-ff-frame-pcs*)
       (or (ts-fc-window-p n pc row pins prior) (ts-fw-slot-p n pc row pins prior)) (ts-ff-frame-aux-p prior))
      (ts-ff-frame-aux-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-ff-frame-count n)
   :in-theory (union-theories '((:induction ts-ff-frame-count) ts-fc-window-p ts-fw-slot-p ts-mp-state-at natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-ff-frame-clock-bound (:instance ts-ff-frame-the-fitted-clock-preserves-the-divider-flags-and-defined-sum-operand
      (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-fw-slot-p n pc row pins prior) (ts-fc-window-p n pc row pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-gw-clock-p ts-mp-env-at posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ff-frame-clears
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fc-clear-rows-p n pc row clears prior) (ts-ff-frame-aux-p prior))
   (ts-ff-frame-aux-p (ts-sscan-finish n clears prior)))
 :hints (("Goal" :induct (ts-fc-clear-rows-p n pc row clears prior)
    :in-theory (union-theories '((:induction ts-fc-clear-rows-p) ts-fc-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ff-frame-short-instruction (pins (car clears)) (n 8)))
    :in-theory (union-theories '(ts-fc-clear-rows-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-frame-columns
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fq-run-p n pc ell row col chunks prior) (ts-ff-frame-aux-p prior))
   (ts-ff-frame-aux-p (ts-sscan-finish n chunks prior)))
 :hints (("Goal" :induct (ts-fq-run-p n pc ell row col chunks prior)
    :in-theory (union-theories '((:induction ts-fq-run-p) ts-fq-run-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ff-frame-short-instruction (pins (car chunks)) (n 8)))
    :in-theory (union-theories '(ts-fq-run-p ts-sscan-finish zp (:e natp) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-ff-frame-rows
 (implies (and (member-equal pc *ts-ff-frame-pcs*) (ts-fm-rows-p n row pc ell rows prior) (ts-ff-frame-aux-p prior))
   (ts-ff-frame-aux-p (ts-fm-after n rows prior)))
 :hints (("Goal" :induct (ts-fm-rows-p n row pc ell rows prior)
    :in-theory (union-theories '((:induction ts-fm-rows-p) ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ff-frame-columns (chunks (car rows)) (n 64) (col 0)))
    :in-theory (union-theories '(ts-fm-rows-p ts-fm-after zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-frame-the-entire-89440-clock-run-reaches-the-first-division-with-its-required-control-state
 (let ((out (ts-mp-state-at 89440 pins prior)))
 (implies (and (member-equal pc '(68 72)) (ts-matrix-site-p pc 0 0 ell pos limit)
      (ts-matrix-aligned-p (ts-fm-clear-pc pc) 0 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
      (ts-nc-live-window-p 89440 pins prior) (ts-ff-frame-aux-p prior))
   (and (ts-ff-frame-aux-p out) (ts-ds-aligned-p (1+ pc) 0 0 ell pos limit (ts-mp-env-at 89440 pins prior)))))
 :hints (("Goal" :use (ts-mat-a-single-uncancelled-history-determines-the-clear-and-multiply-schedules-and-division-entry
       (:instance ts-ff-frame-clears (pc (ts-fm-clear-pc pc)) (n 172) (row 0) (clears (ts-mat-windows 172 pins)))
       (:instance ts-ff-frame-rows (n 172) (row 0) (rows (ts-mat-rows 172 (nthcdr 1376 pins))) (prior (ts-mp-state-at 1376 pins prior))))
   :cases ((equal pc 68))
   :in-theory (union-theories '(ts-mat-a-row-of-multiply-windows-replays-the-original-pin-history ts-ff-products ts-fm-clear-pc
      ts-matrix-aligned-p ts-matrix-coordinate ts-ds-aligned-p ts-ds-coordinate ts-ff-frame-aux-p ts-mp-env-at
      ts-fp-the-safe-flag-predicate-reads-only-prior-registers member-equal car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e binary-*) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ff-frame-sum-steps
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 48 (ts-ff-frame-sum prior))
       (member-equal (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)) *ts-ff-frame-pcs*))
  (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :use ((:instance ts-ff-frame-follow-sum (q nil))
      (:instance ts-ff-frame-the-two-projections-preserve-the-sum-operand-latch (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-ff-frame-the-sum-operand-reads-only-the-starting-register ts-factor-rising-env) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ff-frame-the-whole-fixed-division-keeps-the-activation-lookup-latch
 (implies (and (member-equal pc '(69 73)) (ts-pr-division-rows-hold-p pc pins prior) (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-replay pins prior)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
    :in-theory (union-theories '((:induction ts-row-replay) ts-pr-division-rows-hold-p ts-row-replay endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-ff-frame-sum-steps (p (car pins))))
    :in-theory (union-theories '(ts-pr-division-rows-hold-p ts-row-replay endp member-equal car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-ff-frame-the-eight-clip-clocks-retain-the-activation-entry-conditions
 (implies (and (member-equal pc '(70 74)) (ts-fc-window-p 8 pc row pins prior) (ts-ff-frame-aux-p prior))
    (ts-ff-frame-aux-p (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use ((:instance ts-ff-frame-short-instruction (n 8)))
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e natp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
