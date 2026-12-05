; Follow the trained exponential lookup from the original subtraction through the eight live controller edges to the physical write bus and the next instruction.
(in-package "SV")
(include-book "fitted-trained-attention-exponential-input-from-original-scores" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(defun ts-elu-read-source (age) (ts-norm-a (if (equal age 0) "a_q" "a_operand") nil))
(defun ts-elu-read-guard (age)
 (m5d-vg-all (list (ts-factor-cursor 48 age) (ts-head-clock-sized 64 (ts-elu-read-source age)))))
(defun ts-elu-read-port (age actual)
 (ts-qd-selected (ts-elu-read-guard age) (if actual (ts-norm-a "a_operand" t) (ts-elu-read-source age))))
(ts-factor-compare (ts-elu-read-port 0 t) (ts-elu-read-port 0 nil) ts-elu-read-0)
(ts-factor-compare (ts-elu-read-port 1 t) (ts-elu-read-port 1 nil) ts-elu-read-1)
(local (defthmd ts-elu-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-elu-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-elu-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-elu-known-equality m5d-vg-all ts-elu-eval-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-elu-capture-guard
 (implies (and (bitp age) (ts-factor-clock-p 48 age env) (unsigned-byte-p 64 (svex-eval (ts-elu-read-source age) env)))
  (equal (svex-eval (ts-elu-read-guard age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-elu-read-guard ts-elu-cursor-value ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-elu-eval-bitand ts-row-eval-of-integer bitp car-cons cdr-cons (:e natp) (:e 4vec-bitand) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-read-port-choice
 (implies (bitp age) (equal (svex-eval (ts-elu-read-port age t) env) (svex-eval (ts-elu-read-port age nil) env)))
 :hints (("Goal" :use (ts-elu-read-0 ts-elu-read-1) :in-theory (union-theories '(bitp (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-elu-attention-lookup-loads-its-actual-operand-from-the-subtraction-register
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 48 0 (ts-qn-env p prior)) (unsigned-byte-p 64 (svex-eval (ts-gap-a nil) (ts-qn-env p prior))))
 (equal (svex-eval (ts-fe-operand) (ts-factor-rising-env p q prior)) (svex-eval (ts-gap-a nil) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-elu-capture-guard (age 0) (env (ts-qn-env p prior)))
   (:instance ts-elu-read-port-choice (age 0) (env (ts-qn-env p prior)))
   (:instance ts-rad-a-physical-state-word-follows-one-clock (width 64) (path '("core" . "a_operand")))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-elu-read-guard 0)) (rhs (ts-norm-a "a_operand" t)) (env (ts-qn-env p prior)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-elu-read-guard 0)) (rhs (ts-elu-read-source 0)) (env (ts-qn-env p prior))))
 :in-theory (union-theories '(ts-gap-a ts-fe-operand ts-elu-read-source ts-elu-read-port ts-qd-selected ts-norm-a (:e ts-head-weight-path-compatible-p)
    (:e natp) (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-elu-slot (age head col ell pos limit)
 (if (< age 8) (ts-eprob-point 48 age head col ell pos limit) (ts-eprob-point 49 0 head col ell pos limit)))
(defun ts-elu-step-p (age head col ell pos limit)
 (let ((s (ts-elu-slot age head col ell pos limit)) (next (ts-elu-slot (1+ age) head col ell pos limit)))
 (and (ts-body-canonical-active-p s) (equal (nth 2 s) 48) (equal (nth 3 s) age) (equal (nth 4 s) head)
      (equal (car (s14-progress-decode 48 pos)) 2)
      (iff (ts-exp-cursor-at-p 2 next) (equal age 1))
      (equal (ts-body-next-coordinate s) next))))
(local (fgl::def-fgl-thm ts-elu-step-bits
 (let ((i (loghead 3 a)) (head (loghead 3 h)) (col (loghead 7 j))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
   (implies (ts-cell-coordinates-p head col ell pos limit) (ts-elu-step-p i head col ell pos limit))) :rule-classes nil))
(local (defthmd ts-elu-step
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age))
   (ts-elu-step-p age head col ell pos limit))
 :hints (("Goal" :use ((:instance ts-elu-step-bits (a age) (h head) (j col) (l ell) (p pos) (e limit)))
  :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(defun ts-elu-live-p (age head col ell pos limit pin prior)
 (let ((env (ts-qn-env pin prior)))
  (and (equal (ts-body-state env) (ts-elu-slot age head col ell pos limit))
       (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env)
       (ts-ff-frame-aux-p prior) (ts-exp-matches-p env))))
(local (defthmd ts-elu-fields
 (let ((s (ts-body-state env)))
 (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env)) (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env)) (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))
      (equal (nth 4 s) (svex-eval (ts-gain-row) env)) (equal (nth 8 s) (svex-eval (ts-launch-observe :position) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-elu-clock
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age) (ts-elu-live-p age head col ell pos limit pin prior)
       (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p 48 age env) (ts-engine-active-p env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
        (ts-div-source-ready-p env) (iff (ts-exp-numeric-issue-p env) (equal age 1))
        (implies (equal age 7) (ts-aw-addr-p 48 head col 0 env)))))
 :hints (("Goal" :use (ts-elu-step (:instance ts-elu-fields (env (ts-qn-env pin prior)))
   (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-qn-env pin prior)))
   (:instance ts-engine-op-is-the-program-opcode (env (ts-qn-env pin prior))))
   :in-theory (union-theories '(ts-cell-coordinates-p ts-elu-live-p ts-elu-step-p ts-elu-slot ts-eprob-point ts-awalk-point
    ts-body-state ts-factor-clock-p ts-qa-clock-p ts-aw-addr-p ts-aw-coord-p ts-ard-coordinates-p ts-div-source-ready-p
    ts-exp-numeric-issue-p ts-engine-op ts-gain-row unsigned-byte-p integer-range-p acl2::cons-equal car-cons cdr-cons
    member-equal (:e unsigned-byte-p) (:e expt) (:e ts-div-source-case) (:e ts-aw-slot) (:e ts-aw-site) (:e ts-ard-grid-p) (:e ts-ard-component-p)
    (:e natp) (:e <) (:e member-equal) (:e equal) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-elu-engine-checks
 (implies (and (ts-engine-active-p env) (ts-iter-agrees-p t env) (ts-iter-agrees-p nil env)
          (ts-div-safe-flags-p env) (ts-exp-matches-p env) (ts-div-source-ready-p env))
   (and (ts-body-running-defined-p env) (ts-slow-input-ready-p nil env)
        (unsigned-byte-p 8 (svex-eval (ts-launch-observe :pc) env)) (< (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (ts-exp-the-scheduled-invariant-supplies-the-consumed-response ts-div-the-source-contacts-imply-the-retirement-condition
      ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks ts-engine-ready-arithmetic-discharges-the-running-clock-condition
      ts-engine-active-pc-is-defined (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-source-form
 (and (equal (ts-exp-ss-source) (ts-rms-ss t nil)) (equal (ts-fe-operand) (ts-div-source :a)))
 :hints (("Goal" :in-theory (enable ts-exp-ss-source ts-rms-ss ts-fe-operand ts-norm-a ts-div-source)))))
(local (defthmd ts-elu-flags-at
 (implies (ts-ff-frame-aux-p prior) (and (ts-div-safe-flags-p (ts-qn-env p prior)) (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) (ts-qn-env p prior)))))
 :hints (("Goal" :in-theory (union-theories '(ts-ff-frame-aux-p ts-fp-the-safe-flag-predicate-reads-only-prior-registers ts-elu-source-form ts-ff-frame-the-sum-operand-reads-only-the-starting-register) (theory 'minimal-theory))))))
(local (defthmd ts-elu-frame
 (implies (and (ts-qn-bits-p p) (ts-ff-frame-aux-p prior) (ts-factor-clock-p 48 age (ts-qn-env p prior))
    (ts-div-source-ready-p (ts-qn-env p prior)) (ts-slow-input-ready-p nil (ts-qn-env p prior)))
  (ts-ff-frame-aux-p (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-elu-flags-at)
    (:instance ts-kwalk-cache-and-attention-clocks-preserve-the-registered-sum)
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst nil) (next-rx nil))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p '(nil nil)) (prior (ts-row-state-after prior p))))
  :in-theory (union-theories '(ts-ff-frame-aux-p ts-factor-clock-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits
    (:e member-equal) (:e booleanp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-a-lookup-clock-advances
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age) (ts-qn-bits-p p)
     (ts-elu-live-p age head col ell pos limit p prior) (equal (svex-eval (ts-control-cancel-form) env) 0)
     (ts-exp-source-ready-p env))
  (ts-elu-live-p (1+ age) head col ell pos limit q (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-elu-clock (pin p)) ts-elu-step (:instance ts-elu-flags-at) ts-elu-frame
     (:instance ts-elu-engine-checks (env (ts-qn-env p prior)))
     (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-exp-one-fitted-clock-keeps-the-lookup-on-schedule (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
     (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
  :in-theory (union-theories '(ts-elu-live-p ts-elu-step-p ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits (:e booleanp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-source-check
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-cell-coordinates-p head col ell pos limit) (unsigned-byte-p 3 age)
    (ts-elu-live-p age head col ell pos limit p prior) (equal (svex-eval (ts-control-cancel-form) env) 0)
    (implies (equal age 1) (unsigned-byte-p 64 (svex-eval (ts-fe-operand) env))))
 (and (ts-exp-source-ready-p env) (implies (equal age 1) (ts-fe-request-p 48 env)))))
 :hints (("Goal" :use ((:instance ts-elu-clock (pin p)) ts-elu-flags-at)
  :in-theory (union-theories '(ts-elu-live-p ts-exp-source-ready-p ts-fe-request-p ts-elu-source-form
    (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-elu-start-p (head col ell pos limit pins prior)
 (and (ts-cell-coordinates-p head col ell pos limit)
 (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) (nth 0 pins) prior)
 (unsigned-byte-p 64 (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))
 (ts-nc-live-window-p 8 pins prior)))
(local (defthmd ts-elu-idle
 (iff (ts-dual-lut-idle env) (and (ts-exp-state-ready-p nil env) (equal (svex-eval (ts-exp-field "exp_valid" nil) env) 0)))
 :hints (("Goal" :in-theory (enable ts-dual-lut-idle ts-exp-state-ready-p bitp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-elu-ready-to-live
 (implies (ts-resreg-state-p (ts-eprob-point 48 0 head col ell pos limit) pin prior)
   (ts-elu-live-p 0 head col ell pos limit pin prior))
 :hints (("Goal" :use ((:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p pin)))
   :in-theory (union-theories '(ts-resreg-state-p ts-exp-matches-p ts-exp-cursor-at-p ts-elu-idle
    ts-elu-live-p ts-elu-slot ts-eprob-point ts-awalk-point nth car-cons cdr-cons (:e natp) (:e <) (:e zp) (:e binary-+)
    (:e bitp) (:e endp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-base
 (implies (ts-elu-start-p head col ell pos limit pins prior)
  (ts-elu-live-p 0 head col ell pos limit (nth 0 pins) (ts-mp-state-at 0 pins prior)))
 :hints (("Goal" :use ((:instance ts-elu-ready-to-live (pin (nth 0 pins))))
  :expand ((ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-elu-start-p (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-elu-pos
 (implies (and (posp n) (<= n 8)) (and (unsigned-byte-p 3 (1- n)) (natp (1- n)) (equal (1+ (1- n)) n) (<= (1- n) 8) (< (1- n) 8)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-elu-step-state
 (implies (posp n) (equal (ts-mp-state-at n pins prior) (ts-row-state-after (ts-mp-state-at (1- n) pins prior) (nth (1- n) pins))))
 :hints (("Goal" :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-adjacent
 (implies (posp n)
 (equal (ts-factor-rising-env (nth (1- n) pins) (nth n pins) (ts-mp-state-at (1- n) pins prior)) (ts-mp-env-at n pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-elu-step-state ts-factor-rising-env ts-mp-env-at) (theory 'minimal-theory))))))
(local (defthmd ts-elu-entry-read
 (implies (ts-elu-start-p head col ell pos limit pins prior)
 (and (equal (svex-eval (ts-fe-operand) (ts-mp-env-at 1 pins prior)) (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))
      (unsigned-byte-p 64 (svex-eval (ts-fe-operand) (ts-mp-env-at 1 pins prior)))))
 :hints (("Goal" :use (ts-elu-base (:instance ts-elu-adjacent (n 1))
  (:instance ts-elu-clock (age 0) (pin (nth 0 pins)) (prior (ts-mp-state-at 0 pins prior)))
  (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8) (i 0))
  (:instance ts-elu-attention-lookup-loads-its-actual-operand-from-the-subtraction-register
   (p (nth 0 pins)) (q (nth 1 pins)) (prior (ts-mp-state-at 0 pins prior))))
 :in-theory (union-theories '(ts-elu-start-p ts-mp-env-at (:e unsigned-byte-p) (:e natp) (:e posp) (:e binary-+) (:e <) (:e equal))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-elu-count (n) (if (zp n) 0 (1+ (ts-elu-count (1- n))))))
(defthmd ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry
 (implies (and (ts-elu-start-p head col ell pos limit pins prior) (natp n) (<= n 8))
   (ts-elu-live-p n head col ell pos limit (nth n pins) (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-elu-count n) :in-theory (union-theories '((:induction ts-elu-count) natp zp) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use (ts-elu-pos ts-elu-step-state ts-elu-entry-read
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8) (i (1- n)))
    (:instance ts-elu-source-check (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior)))
    (:instance ts-elu-a-lookup-clock-advances (age (1- n)) (p (nth (1- n) pins)) (q (nth n pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :cases ((equal (1- n) 1))
    :in-theory (union-theories '(ts-elu-start-p ts-mp-env-at natp zp posp (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)
  ("Subgoal *1/1" :use ts-elu-base :in-theory (union-theories '(natp zp (:e zp)) (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd ts-elu-age-bounds
 (implies (unsigned-byte-p 3 age) (and (natp age) (< age 8) (<= age 8)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-elu-live-prefix
 (let ((env (ts-mp-env-at age pins prior)))
 (implies (and (ts-elu-start-p head col ell pos limit pins prior) (unsigned-byte-p 3 age))
   (and (ts-factor-clock-p 48 age env) (ts-qa-clock-p env) (ts-qn-bits-p (nth age pins))
     (implies (equal age 1) (ts-fe-request-p 48 env)) (implies (equal age 7) (ts-aw-addr-p 48 head col 0 env)))))
 :hints (("Goal" :use (ts-elu-entry-read ts-elu-age-bounds
    (:instance ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry (n age))
    (:instance ts-elu-clock (pin (nth age pins)) (prior (ts-mp-state-at age pins prior)))
    (:instance ts-elu-source-check (p (nth age pins)) (prior (ts-mp-state-at age pins prior)))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8) (i age)))
  :in-theory (union-theories '(ts-elu-start-p ts-mp-env-at (:e unsigned-byte-p) (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-shift-env
 (implies (natp n) (equal (ts-mp-env-at n (nthcdr 1 pins) (ts-mp-state-at 1 pins prior)) (ts-mp-env-at (1+ n) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at acl2::nth-of-nthcdr acl2::nfix-when-natp
  ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e nfix) commutativity-of-+) (theory 'minimal-theory))))))
(local (defthmd ts-elu-align-index
 (implies (and (posp n) (<= n 6)) (and (equal (+ (1- n) 1) n) (unsigned-byte-p 3 n) (unsigned-byte-p 3 (1+ n)) (natp (1- n)) (<= (1- n) 6)))
 :hints (("Goal" :in-theory (enable natp posp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-elu-cancel-one
 (implies (natp n) (and (equal (+ -1 n 1) n) (equal (+ (+ -1 n) 1) n)))))
(local (defthmd ts-elu-align-extension
 (implies (and (posp n) (ts-fa-aligned-p (1- n) 48 (nthcdr 1 pins) (ts-mp-state-at 1 pins prior))
    (ts-factor-clock-p 48 (1+ n) (ts-mp-env-at (1+ n) pins prior)) (ts-qn-bits-p (nth n pins)))
 (ts-fa-aligned-p n 48 (nthcdr 1 pins) (ts-mp-state-at 1 pins prior)))
 :hints (("Goal" :expand ((ts-fa-aligned-p n 48 (nthcdr 1 pins) (ts-mp-state-at 1 pins prior)))
    :in-theory (union-theories '(ts-elu-shift-env acl2::nth-of-nthcdr acl2::nfix-when-natp natp posp zp
       associativity-of-+ ts-elu-cancel-one (:e nfix) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-elu-align
 (implies (and (ts-elu-start-p head col ell pos limit pins prior) (natp n) (<= n 6))
 (ts-fa-aligned-p n 48 (nthcdr 1 pins) (ts-mp-state-at 1 pins prior)))
 :hints (("Goal" :induct (ts-elu-count n) :in-theory (union-theories '((:induction ts-elu-count) zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-elu-align-extension ts-elu-align-index (:instance ts-elu-live-prefix (age n)) (:instance ts-elu-live-prefix (age (1+ n))))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-fa-aligned-p 0 48 (nthcdr 1 pins) (ts-mp-state-at 1 pins prior))) :use ((:instance ts-elu-live-prefix (age 1)))
    :in-theory (union-theories '(ts-elu-shift-env natp zp (:e zp) (:e unsigned-byte-p) (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))))))
(defun ts-elu-ref (operand) (nth (s14-exp-index-of operand) (exp-words)))
(defthmd ts-elu-the-last-exponential-clock-delivers-the-trained-exponential-of-the-original-operand
 (let ((value (ts-elu-ref (svex-eval (ts-gap-a nil) (ts-mp-env-at 0 pins prior)))))
 (implies (ts-elu-start-p head col ell pos limit pins prior)
  (and (unsigned-byte-p 31 value)
       (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) value)
       (ts-aw-addr-p 48 head col 0 (ts-mp-env-at 7 pins prior)) (ts-qa-clock-p (ts-mp-env-at 7 pins prior)))))
 :hints (("Goal" :use (ts-elu-entry-read (:instance ts-elu-align (n 6)) (:instance ts-elu-live-prefix (age 7))
    (:instance ts-fa-attention-and-swiglu-retire-the-exponential-of-the-original-signed-operand
      (pc 48) (pins (nthcdr 1 pins)) (prior (ts-mp-state-at 1 pins prior))))
  :in-theory (union-theories '(ts-elu-shift-env ts-elu-ref ts-fa-word (:e unsigned-byte-p) (:e binary-+) (:e natp) (:e <) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-elu-eight-exponential-clocks-restore-the-idle-lookup-at-the-same-head-and-position
 (implies (ts-elu-start-p head col ell pos limit pins prior)
  (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 8 pins) (ts-mp-state-at 8 pins prior)))
 :hints (("Goal" :use ((:instance ts-elu-the-live-exponential-entry-determines-all-eight-clocks-and-the-following-sum-entry (n 8))
    (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (nth 8 pins)) (prior (ts-mp-state-at 8 pins prior))))
    :in-theory (union-theories '(ts-elu-live-p ts-elu-slot ts-resreg-state-p ts-elu-idle ts-exp-matches-p
      ts-exp-cursor-at-p ts-eprob-point ts-awalk-point nth car-cons cdr-cons (:e member-equal) (:e natp) (:e <) (:e zp)
      (:e binary-+) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-elu-shift-eight-env
 (implies (natp n) (equal (ts-mp-env-at n (nthcdr 8 pins) (ts-mp-state-at 8 pins prior)) (ts-mp-env-at (+ 8 n) pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at acl2::nth-of-nthcdr acl2::nfix-when-natp
  ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e nfix) commutativity-of-+ (:e binary-+)) (theory 'minimal-theory))))))
(local (defthmd ts-elu-word-64 (unsigned-byte-p 64 (ts-esub-original head col prior))
 :hints (("Goal" :in-theory (enable ts-esub-original ts-gap-word bitops::unsigned-byte-p-of-loghead)))))
(defthmd ts-elu-at-sixteen-clocks-the-original-score-difference-has-reached-the-trained-lookup-result
 (let ((value (ts-elu-ref (ts-esub-original head col prior))))
 (implies (and (ts-esub-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (ts-nc-live-window-p 16 pins prior))
   (and (unsigned-byte-p 31 value)
        (equal (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 15 pins prior)) value)
        (ts-aw-addr-p 48 head col 0 (ts-mp-env-at 15 pins prior)) (ts-qa-clock-p (ts-mp-env-at 15 pins prior))
        (ts-resreg-state-p (ts-eprob-point 49 0 head col ell pos limit) (nth 16 pins) (ts-mp-state-at 16 pins prior)))))
 :hints (("Goal" :use (ts-esub-the-original-maximum-minus-score-reaches-the-exponential-operand-register
    ts-esub-the-eight-live-subtraction-clocks-reach-the-exponential-instruction-for-the-same-score ts-elu-word-64
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 8) (n 8))
    (:instance ts-elu-the-last-exponential-clock-delivers-the-trained-exponential-of-the-original-operand
      (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
    (:instance ts-elu-eight-exponential-clocks-restore-the-idle-lookup-at-the-same-head-and-position
      (pins (nthcdr 8 pins)) (prior (ts-mp-state-at 8 pins prior))))
   :in-theory (union-theories '(ts-elu-start-p ts-esub-entry ts-elu-shift-eight-env acl2::nth-of-nthcdr acl2::nfix-when-natp
    ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e equal) (:e natp) (:e nfix) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
