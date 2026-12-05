; Derive both layer residuals on 1024 original clock samples and pass the trained vector and registers directly into feed-forward normalization.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-sum-latch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-resreg-pcs* '(53 54 55 56 57 58 84 85 86 87 88 89))
(defun ts-resreg-sum-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-resreg-pcs*) (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-resreg-sum-port (next)
 (ts-qd-selected (ts-resreg-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-resreg-sum-port t) (ts-resreg-sum-port nil) ts-resreg-physical-sum-holds)
(local (defthmd ts-resreg-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-resreg-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-resreg-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-resreg-known-equality ts-resreg-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-resreg-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-resreg-sum-guard-on
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-resreg-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-sum-guard ts-resreg-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-resreg-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-resreg-both-output-projections-and-residuals-preserve-the-physical-sum-operand
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-resreg-physical-sum-holds ts-resreg-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-resreg-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-resreg-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-resreg-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-resreg-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-resreg-a-projection-or-residual-clock-retains-the-registered-sum
 (let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
            (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
   (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior))))
 :hints (("Goal" :use ((:instance ts-resreg-follow-sum (q nil))
     (:instance ts-resreg-both-output-projections-and-residuals-preserve-the-physical-sum-operand (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-factor-rising-env ts-ff-frame-the-sum-operand-reads-only-the-starting-register) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
(defun ts-resreg-state-p (s pin prior)
 (let ((env (ts-qn-env pin prior)))
 (and (equal (ts-body-state env) s) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
      (ts-ff-frame-aux-p prior) (ts-dual-lut-ready-p prior))))
(defun ts-resreg-ordinary-p (s)
 (and (ts-body-canonical-active-p s) (ts-midexp-cursor s) (not (ts-div-source-case (nth 2 s)))
      (not (equal (car (s14-progress-decode (nth 2 s) (nth 8 s))) 9)) (member-equal (nth 2 s) *ts-resreg-pcs*)))
(local (defthmd ts-resreg-four-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-resreg-ordinary-contacts
 (let ((s (ts-body-state env)))
 (implies (and (ts-resreg-ordinary-p s) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)
        (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env)) (ts-div-source-ready-p env)
        (ts-factor-clock-p (nth 2 s) (nth 3 s) env)
        (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-resreg-pcs*)
        (< (svex-eval (ts-launch-observe :pc) env) 99) (ts-slow-input-ready-p nil env) (ts-body-running-defined-p env))))
 :hints (("Goal" :use (ts-resreg-four-fields ts-engine-op-is-the-program-opcode ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil))
     ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition)
  :in-theory (union-theories '(ts-resreg-ordinary-p ts-midexp-cursor ts-factor-clock-p ts-engine-op ts-iter-extra-contacts-p
    ts-exp-inputs-ready-p ts-exp-numeric-issue-p ts-div-source-ready-p (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-resreg-an-ordinary-live-output-clock-advances-the-cursor-and-preserves-both-engines-faults-lookup-and-sum
 (implies (and (ts-resreg-ordinary-p s) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
      (equal (svex-eval (ts-control-cancel-form) (ts-qn-env p prior)) 0))
   (and (ts-factor-clock-p (nth 2 s) (nth 3 s) (ts-qn-env p prior))
        (ts-resreg-state-p (ts-body-next-coordinate s) q (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-resreg-ordinary-contacts (env (ts-qn-env p prior)))
    (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers)
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p q) (prior (ts-row-state-after prior p)))
    ts-resreg-a-projection-or-residual-clock-retains-the-registered-sum
    ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle)
  :in-theory (union-theories '(ts-resreg-state-p ts-ff-frame-aux-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-resrow-pc (pc i) (if (logbitp 3 i) (1+ pc) pc))
(defun ts-resrow-coordinate (pc i ell pos limit)
 (if (equal i 1024) (ts-pc-coordinate (1+ pc) 8 63 ell pos limit)
     (ts-pc-coordinate (ts-resrow-pc pc i) (loghead 3 i) (logtail 4 i) ell pos limit)))
(defun ts-resrow-domain (pc ell pos limit)
 (and (member-equal pc '(57 88)) (ts-pc-site-p pc 0 ell pos limit)))
(defun ts-resrow-layout (pc i ell pos limit)
 (let* ((at (ts-resrow-pc pc i)) (age (loghead 3 i)) (row (logtail 4 i)) (s (ts-resrow-coordinate pc i ell pos limit)))
  (and (ts-pc-site-p at row ell pos limit) (member-equal at '(57 58 88 89)) (member-equal at *ts-resreg-pcs*)
       (unsigned-byte-p 8 at) (< at 99) (unsigned-byte-p 3 age) (unsigned-byte-p 7 age)
       (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) at) (equal (nth 3 s) age) (equal (nth 8 s) pos)
       (equal s (ts-pc-coordinate at age row ell pos limit))
       (equal (ts-resrow-coordinate pc (1+ i) ell pos limit) (ts-pc-coordinate at (1+ age) row ell pos limit)))))
(local (fgl::def-fgl-thm ts-resrow-checked-layout
 (let ((i (loghead 10 i)) (pc (if attention 57 88)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (ts-resrow-domain pc ell pos limit) (ts-resrow-layout pc i ell pos limit))) :rule-classes nil))
(local (defthmd ts-resrow-layout-in-range
 (implies (and (unsigned-byte-p 10 i) (ts-resrow-domain pc ell pos limit)) (ts-resrow-layout pc i ell pos limit))
 :hints (("Goal" :use ((:instance ts-resrow-checked-layout (attention (equal pc 57))))
   :in-theory (union-theories '(ts-resrow-domain ts-pc-site-p member-equal acl2::loghead-identity car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-resrow-checked-decodes
 (let ((p (loghead 7 pos))) (and (ts-midrms-no-issue 57 p) (ts-midrms-no-issue 58 p) (ts-midrms-no-issue 88 p) (ts-midrms-no-issue 89 p)))
 :rule-classes nil))
(local (defthmd ts-resrow-four-decodes
 (implies (and (member-equal at '(57 58 88 89)) (unsigned-byte-p 7 pos)) (ts-midrms-no-issue at pos))
 :hints (("Goal" :use (ts-resrow-checked-decodes)
    :in-theory (union-theories '(member-equal acl2::loghead-identity car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-resrow-the-ordinary-clock-at-every-residual-age-has-the-next-trained-controller-coordinate
 (let ((s (ts-resrow-coordinate pc i ell pos limit)))
  (implies (and (unsigned-byte-p 10 i) (ts-resrow-domain pc ell pos limit))
     (and (ts-resreg-ordinary-p s) (equal (ts-body-next-coordinate s) (ts-resrow-coordinate pc (1+ i) ell pos limit)))))
 :hints (("Goal" :use (ts-resrow-layout-in-range (:instance ts-resrow-four-decodes (at (ts-resrow-pc pc i)))
     (:instance ts-pc-all-four-residual-instructions-follow-the-reference-program (pc (ts-resrow-pc pc i)) (age (loghead 3 i)) (row (logtail 4 i))))
    :in-theory (union-theories '(ts-resrow-domain ts-pc-site-p ts-resrow-layout ts-midrms-no-issue ts-resreg-ordinary-p ts-midexp-cursor ts-pc-program-step)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defun ts-resrow-count (n) (if (zp n) 0 (1+ (ts-resrow-count (1- n))))))
(local (defthmd ts-resrow-previous (implies (and (posp n) (<= n 1024))
  (and (natp (1- n)) (<= (1- n) 1024) (unsigned-byte-p 10 (1- n)) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp posp)))))
(defthmd ts-resrow-one-residual-entry-determines-all-1024-physical-cursors-and-live-registers
 (implies (and (natp n) (<= n 1024) (ts-resrow-domain pc ell pos limit)
     (ts-resreg-state-p (ts-resrow-coordinate pc 0 ell pos limit) (nth 0 pins) prior) (ts-nc-live-window-p n pins prior))
   (ts-resreg-state-p (ts-resrow-coordinate pc n ell pos limit) (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-resrow-count n) :in-theory (union-theories '((:induction ts-resrow-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-resrow-previous
       (:instance ts-resrow-the-ordinary-clock-at-every-residual-age-has-the-next-trained-controller-coordinate (i (1- n)))
       (:instance ts-resreg-an-ordinary-live-output-clock-advances-the-cursor-and-preserves-both-engines-faults-lookup-and-sum
         (s (ts-resrow-coordinate pc (1- n) ell pos limit)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-mp-state-at n pins prior) (ts-nc-live-window-p n pins prior))
    :in-theory (union-theories '(ts-mp-env-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))


(local (include-book "std/lists/nth" :dir :system))
(local (defthmd ts-range-tick-order
 (implies (and (natp k) (posp n))
   (and (natp (1+ k)) (natp (1- n)) (equal (+ (1+ k) (1- n)) (+ k n))))))
(local (defun ts-range-tick-induct (n k i)
 (if (or (zp n) (zp i)) k (ts-range-tick-induct (1- n) (1+ k) (1- i)))))
(local (defthmd ts-range-tick-at
 (implies (and (natp k) (natp n) (natp i) (< i n))
    (equal (nth i (ts-fb-ticks n k pins)) (nth (+ k i) pins)))
 :hints (("Goal" :induct (ts-range-tick-induct n k i)
       :expand ((ts-fb-ticks n k pins) (:free (v vs) (nth i (cons v vs))))
       :in-theory (e/d (ts-range-tick-induct ts-range-tick-order natp zp) (nth ts-fb-ticks))))))
(defthmd ts-range-length
 (implies (natp n) (equal (len (ts-fb-ticks n k pins)) n))
 :hints (("Goal" :induct (ts-fb-ticks n k pins) :in-theory (e/d (ts-fb-ticks natp zp len) (nth)))))

(local (defthmd ts-range-tick-next
 (implies (natp k)
  (equal (ts-row-state-after (ts-mp-state-at k pins prior) (nth k pins)) (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ k) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-range-tick-range
 (implies (and (natp k) (natp n) (posp i) (<= i n))
    (and (< (1- i) n) (natp (1- i)) (natp (+ k (1- i))) (equal (1+ (+ k (1- i))) (+ k i))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defun ts-range-count (i) (if (zp i) 0 (1+ (ts-range-count (1- i))))))
(defthmd ts-range-tick-state
 (implies (and (natp k) (natp n) (natp i) (<= i n))
  (equal (ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-state-at (+ k i) pins prior)))
 :hints (("Goal" :induct (ts-range-count i) :in-theory (union-theories '((:induction ts-range-count) ts-mp-state-at zp natp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-range-tick-range)
     :expand ((ts-mp-state-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
     :in-theory (union-theories '(ts-range-tick-at ts-range-tick-next natp zp posp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp fix acl2::commutativity-of-+ acl2::unicity-of-0 (:e zp))
                                    (theory 'minimal-theory)))))

(defthmd ts-range-tick-env
 (implies (and (natp k) (natp n) (natp i) (< i n))
  (equal (ts-mp-env-at i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at (+ k i) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-range-tick-state ts-range-tick-at ts-mp-env-at natp) (theory 'minimal-theory)))))

(defthmd ts-range-prefix-live
 (implies (and (natp k) (natp n) (natp i) (<= i n) (ts-nc-live-window-p (+ k n) pins prior))
   (ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
 :hints (("Goal" :induct (ts-range-count i) :in-theory (union-theories '((:induction ts-range-count) ts-nc-live-window-p zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-range-tick-range
       (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (+ k (1- i))) (n (+ k n))))
    :expand ((ts-nc-live-window-p i (ts-fb-ticks n k pins) (ts-mp-state-at k pins prior)))
    :in-theory (union-theories '(ts-range-tick-env ts-range-tick-at natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-resrow-run-p (pc ell pos limit pins prior)
 (and (ts-resrow-domain pc ell pos limit) (ts-resreg-state-p (ts-resrow-coordinate pc 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p 1024 pins prior)))
(local (defthmd ts-resrow-defined-sum
 (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (natp i) (<= i 1024))
  (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use ((:instance ts-resrow-one-residual-entry-determines-all-1024-physical-cursors-and-live-registers (n i))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 1024)))
  :in-theory (union-theories '(ts-resrow-run-p ts-resreg-state-p ts-ff-frame-aux-p ts-mp-env-at
      ts-ff-frame-the-sum-operand-reads-only-the-starting-register (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-resrow-records (n k pins)
 (if (zp n) nil
    (cons (list (ts-fb-ticks 8 k pins) (ts-fb-ticks 8 (+ 8 k) pins))
          (ts-resrow-records (1- n) (+ 16 k) pins))))
(local (defthmd ts-resrow-offsets
 (implies (and (natp k) (<= (+ 16 k) 1024))
 (and (natp (+ 8 k)) (<= (+ 8 k) 1024) (natp (+ 16 k)) (natp (+ 2 k)) (natp (+ 10 k)) (<= (+ 2 k) 1024) (<= (+ 10 k) 1024)
      (equal (+ 8 (+ 8 k)) (+ 16 k)) (equal (+ 2 (+ 8 k)) (+ 10 k))))))
(local (defthmd ts-resrow-a-pair
 (let* ((start (ts-mp-state-at k pins prior)) (add (ts-fb-ticks 8 k pins)) (clip (ts-fb-ticks 8 (+ 8 k) pins)))
  (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (natp k) (<= (+ 16 k) 1024))
    (and (ts-pc-pair-live-p pc add clip start) (equal (ts-ap-after-row add clip start) (ts-mp-state-at (+ 16 k) pins prior)))))
 :hints (("Goal" :use (ts-resrow-offsets
     (:instance ts-resrow-defined-sum (i (+ 2 k))) (:instance ts-resrow-defined-sum (i (+ 10 k)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 1024) (i (+ 8 k)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 1024) (i (+ 16 k)))
     (:instance ts-range-prefix-live (i 8) (n 8)) (:instance ts-range-prefix-live (i 8) (n 8) (k (+ 8 k))))
   :in-theory (union-theories '(ts-resrow-run-p ts-pc-pair-live-p ts-pc-issue-defined-p ts-ap-after-row ts-range-tick-state
       ts-range-tick-env ts-range-length commutativity-of-+ (:e natp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-resrow-walk (n k) (if (zp n) k (ts-resrow-walk (1- n) (+ 16 k)))))
(local (defthmd ts-resrow-clock-order
 (implies (and (posp n) (natp k) (<= (+ k (* 16 n)) 1024))
   (and (natp (+ 16 k)) (natp (1- n)) (<= (+ 16 k) 1024)
       (equal (+ (+ 16 k) (* 16 (1- n))) (+ k (* 16 n)))))))
(defthmd ts-resrow-the-paired-add-and-store-records-use-the-original-1024-pin-samples
 (let ((rec (ts-resrow-records n k pins)) (start (ts-mp-state-at k pins prior)))
  (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (natp n) (natp k) (<= (+ k (* 16 n)) 1024))
    (and (ts-pc-live-rows n pc rec start) (equal (ts-pv-after n rec start) (ts-mp-state-at (+ k (* 16 n)) pins prior)))))
 :hints (("Goal" :induct (ts-resrow-walk n k) :in-theory (union-theories '((:induction ts-resrow-walk) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-resrow-clock-order ts-resrow-a-pair)
    :in-theory (union-theories '(ts-resrow-records ts-pv-after ts-pc-live-rows natp posp zp car-cons cdr-cons endp
         (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-resrow-records ts-pv-after ts-pc-live-rows natp zp endp acl2::unicity-of-0 commutativity-of-+ fix (:e endp) (:e binary-*) (:e zp) (:e equal))
      (theory 'minimal-theory)))))


(defun ts-resrow-before (pc ell pos ram tape) (ts-fj-layer-state (if (equal pc 57) 27 42) ell pos ram tape))
(defun ts-resrow-after (pc ell pos ram tape)
 (if (equal pc 57) (ts-fj-layer-state 28 ell pos ram tape) (acl2::tp-run-plan (acl2::tp-layer ell pos) ram (acl2::stories260k-fixed-rom) tape)))
(local (defthmd ts-resrow-model-block
 (equal (acl2::tp-run-plan (list b) ram rom tape) (acl2::tp-run-block (acl2::tp-count b) b ram rom tape))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-run-plan car-cons cdr-cons (:e car) (:e cdr) (:e atom) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-resrow-cut
 (let* ((rom (acl2::stories260k-fixed-rom)) (b (acl2::s14-residual-block ell pos)) (before (ts-resrow-before pc ell pos ram tape)))
  (equal (acl2::tp-run-block (acl2::tp-count b) b before rom tape) (ts-resrow-after pc ell pos ram tape)))
 :hints (("Goal" :cases ((equal pc 57)) :use ((:instance acl2::s14-layer-has-two-identical-residual-blocks (acl2::ell ell) (acl2::pos pos))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 42 (acl2::tp-layer ell pos))) (acl2::q (list (acl2::s14-residual-block ell pos)))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
       (:instance acl2::s14-splitting-a-reference-plan-preserves-execution
          (acl2::p (take 27 (acl2::tp-layer ell pos))) (acl2::q (list (acl2::s14-residual-block ell pos)))
          (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-resrow-before ts-resrow-after ts-fj-layer-state acl2::s14-m1-layer-state ts-resrow-model-block)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-resrow-zero (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-resrow-first-pin
 (equal (ts-pc-next-pin (ts-resrow-records 64 0 pins) q) (nth 0 pins))
 :hints (("Goal" :expand ((ts-resrow-records 64 0 pins) (ts-fb-ticks 8 0 pins))
    :in-theory (union-theories '(ts-pc-next-pin nth car-cons cdr-cons (:e zp) (:e consp) (:e binary-+) (:e equal))
         (theory 'minimal-theory))))))
(defthmd ts-resrow-the-1024-fitted-residual-clocks-compute-the-real-program-cut-for-every-layer-and-position
 (let ((before (ts-resrow-before pc ell pos ram tape)) (out (ts-resrow-after pc ell pos ram tape)) (after (ts-mp-state-at 1024 pins prior)))
  (implies (and (ts-resrow-run-p pc ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape))
    (and (ts-ref-x-ram-agrees-p after out tape) (ts-pv-output-agrees-p after out tape)
         (ts-resreg-state-p (ts-pc-coordinate (1+ pc) 8 63 ell pos limit) (nth 1024 pins) after))))
 :hints (("Goal" :use (ts-resrow-cut (:instance ts-resrow-the-paired-add-and-store-records-use-the-original-1024-pin-samples (k 0) (n 64))
     (:instance ts-resrow-one-residual-entry-determines-all-1024-physical-cursors-and-live-registers (n 1024))
     (:instance ts-pc-one-entry-executes-the-entire-corresponding-model-residual (q (nth 1024 pins))
       (records (ts-resrow-records 64 0 pins)) (ram (ts-resrow-before pc ell pos ram tape))))
   :in-theory (union-theories '(ts-resrow-run-p ts-resrow-domain ts-resrow-first-pin ts-resrow-zero ts-pc-aligned-p ts-resrow-coordinate ts-resrow-pc
     ts-resreg-state-p (:e ts-resrow-pc) (:e logbitp) (:e loghead) (:e logtail) (:e natp) (:e binary-+) (:e binary-*) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-resrow-shift-pin
 (equal (nth 0 (nthcdr 1024 pins)) (nth 1024 pins))
 :hints (("Goal" :in-theory (union-theories '(acl2::nth-of-nthcdr (:e nfix) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
 (let ((after (ts-mp-state-at 1024 pins prior)) (tail (nthcdr 1024 pins)) (before (ts-fj-layer-state 27 ell pos ram tape)))
  (implies (and (ts-resrow-run-p 57 ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior before tape) (ts-pv-output-agrees-p prior before tape))
    (and (ts-ref-x-ram-agrees-p after (ts-fj-layer-state 28 ell pos ram tape) tape)
        (ts-midrms-aligned-p 59 0 ell pos limit (nth 0 tail) after) (unsigned-byte-p 48 (ts-ff-frame-sum after)))))
 :hints (("Goal" :use ((:instance ts-resrow-the-1024-fitted-residual-clocks-compute-the-real-program-cut-for-every-layer-and-position (pc 57)))
   :in-theory (union-theories '(ts-resrow-before ts-resrow-after ts-resreg-state-p ts-ff-frame-aux-p ts-midrms-aligned-p ts-midrms-coordinate
     ts-pc-coordinate ts-nc-coordinate ts-resrow-shift-pin (:e member-equal) (:e <) (:e equal) (:e binary-+))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-resrow-from-the-fifth-attention-residual-to-the-trained-temperature-one-commit
 (let* ((entry (ts-mp-state-at 1024 history origin)) (all-pins (nthcdr 1024 history))
        (prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))
        (rom (acl2::stories260k-fixed-rom))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p origin (ts-fj-layer-state 27 4 pos ram tape) tape)
     (ts-pv-output-agrees-p origin (ts-fj-layer-state 27 4 pos ram tape) tape)
     (ts-resreg-state-p (ts-resrow-coordinate 57 0 4 pos pos) (nth 0 history) origin)
     (ts-nc-live-window-p 270096 history origin)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-sumlatch-from-the-fifth-normalization-entry-the-sum-operand-and-temperature-one-token-follow-from-the-clock-history
          (entry (ts-mp-state-at 1024 history origin)) (all-pins (nthcdr 1024 history)))
     (:instance ts-resrow-the-attention-residual-supplies-the-trained-inputs-and-registers-of-the-feedforward-normalizer
          (ell 4) (limit pos) (pins history) (prior origin))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 270096) (i 1024) (pins history) (prior origin))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 1024) (n 269072) (pins history) (prior origin)))
   :in-theory (union-theories '(ts-resrow-run-p ts-resrow-domain ts-pc-site-p (:e member-equal) (:e unsigned-byte-p) (:e natp) (:e binary-+) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
