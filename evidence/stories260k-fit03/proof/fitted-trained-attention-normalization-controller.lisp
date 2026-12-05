; Derive the 128-clock attention normalization sequence from its physical
; row entry and positive memory denominator, including all engine contacts.
(in-package "SV")
(include-book "fitted-trained-attention-normalization-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-vnc-domain (age row ell pos limit)
 (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 7 age) (unsigned-byte-p 6 row)))
(defun ts-vnc-coordinate (age row ell pos limit)
 (ts-awalk-point 52 age row 0 0 ell pos limit))
(defun ts-vnc-successor (age row ell pos limit)
 (cond ((< age 127) (ts-vnc-coordinate (1+ age) row ell pos limit))
       ((< row 63) (ts-vnc-coordinate 0 (1+ row) ell pos limit))
       (t (ts-awalk-point 53 0 0 0 0 ell pos limit))))
(defun ts-vnc-model-p (age row ell pos limit)
 (let ((s (ts-vnc-coordinate age row ell pos limit)))
  (and (ts-body-canonical-active-p s) (ts-midexp-cursor s)
       (ts-iter-model-active-p nil s)
       (equal (ts-body-next-coordinate s) (ts-vnc-successor age row ell pos limit)))))
(local (fgl::def-fgl-thm ts-vnc-model-bits
 (let ((age (loghead 7 a)) (row (loghead 6 r))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 e)))
  (implies (ts-vnc-domain age row ell pos limit) (ts-vnc-model-p age row ell pos limit)))
 :rule-classes nil))
(local (defthmd ts-vnc-model
 (implies (ts-vnc-domain age row ell pos limit) (ts-vnc-model-p age row ell pos limit))
 :hints (("Goal" :use ((:instance ts-vnc-model-bits (a age) (r row) (l ell) (p pos) (e limit)))
 :in-theory (union-theories '(ts-vnc-domain ts-rwalk-domain acl2::loghead-identity (:e unsigned-byte-p) (:e equal))
   (theory 'minimal-theory))))))
(local (defthmd ts-vnc-fields
 (let ((s (ts-body-state env)))
  (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
       (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env))
       (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
       (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))
       (equal (nth 4 s) (svex-eval (ts-gain-row) env))
       (equal (nth 5 s) (svex-eval (ts-launch-observe :column) env))
       (equal (nth 6 s) (svex-eval (ts-launch-observe :inner) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr)
      (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(defthmd ts-vnc-the-normalization-state-establishes-the-physical-fetch-and-store-contacts
 (implies (and (ts-vnc-domain age row ell pos limit)
               (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
               (equal (svex-eval (ts-control-cancel-form) env) 0))
  (and (ts-factor-clock-p 52 age env) (ts-qa-clock-p env)
       (implies (bitp age)
        (and (ts-ard-clock-p :normalize 52 age row 0 0 env) (ts-hraw-clock-p 52 age row env)))
       (implies (equal age 127) (ts-aw-addr-p 52 row 0 0 env))))
 :hints (("Goal" :use (ts-vnc-fields
   (:instance bitops::unsigned-byte-p-incr (acl2::a 6) (acl2::b 10) (acl2::x row)))
  :in-theory (union-theories '(ts-vnc-domain ts-vnc-coordinate ts-awalk-point ts-factor-clock-p ts-qa-clock-p ts-hraw-clock-p
    ts-ard-clock-p ts-ard-coordinates-p ts-aw-addr-p ts-aw-coord-p acl2::unsigned-byte-p-forward
    (:e ts-aw-slot) (:e ts-aw-site) (:e member-equal) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e ts-ard-pcs)
    (:e ts-aw-site) (:e natp) (:e <) (:e unsigned-byte-p) nth acl2::cons-equal car-cons cdr-cons (:e car) (:e cdr)
    (:e endp) (:e consp) (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-vnc-ready
 (implies (and (ts-vnc-domain age row ell pos limit)
          (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
          (equal (svex-eval (ts-control-cancel-form) env) 0)
          (ts-div-safe-flags-p env) (ts-iter-agrees-p nil env) (ts-iter-agrees-p t env))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env)
        (ts-body-running-defined-p env)
        (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-vnc-model ts-vnc-fields ts-engine-op-is-the-program-opcode
     ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks
     ts-engine-ready-arithmetic-discharges-the-running-clock-condition
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil)))
   :in-theory (union-theories '(ts-vnc-model-p ts-midexp-cursor ts-vnc-coordinate ts-awalk-point ts-iter-extra-contacts-p
       ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p ts-div-source-ready-p ts-div-safe-flags-p ts-div-flag ts-engine-core-bit
       nth car-cons cdr-cons (:e car) (:e cdr) (:e zp) (:e binary-+) (:e consp) (:e endp) (:e ts-div-source-case)
       (:e equal) (:e <)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnc-div-source-ready
 (implies (and (equal (ts-body-state env) (ts-vnc-coordinate age row ell pos limit))
          (implies (equal age 2) (and (unsigned-byte-p 40 (svex-eval (ts-vnd-denominator) env))
                                   (< 0 (svex-eval (ts-vnd-denominator) env)))))
   (ts-div-source-ready-p env))
 :hints (("Goal" :use (ts-vnc-fields)
  :in-theory (union-theories '(ts-vnc-coordinate ts-awalk-point ts-div-source-ready-p ts-vnd-denominator
     ts-hraw-q ts-ahead-width ts-div-source nth car-cons cdr-cons
     (:e ts-div-source-case) (:e car) (:e cdr) (:e zp) (:e binary-+) (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-vnc-one-live-normalization-clock-advances-the-controller-and-preserves-the-engine-invariants
 (let* ((env (ts-qn-env p prior)) (next (ts-row-state-after prior p))
        (s (ts-vnc-coordinate age row ell pos limit))
        (den (svex-eval (ts-vnd-denominator) env)))
  (implies (and (ts-vnc-domain age row ell pos limit) (ts-resreg-state-p s p prior) (ts-qn-bits-p p)
         (equal (svex-eval (ts-control-cancel-form) env) 0)
         (implies (equal age 2) (and (unsigned-byte-p 40 den) (< 0 den))))
    (ts-resreg-state-p (ts-vnc-successor age row ell pos limit) q next)))
 :hints (("Goal" :use (ts-vnc-model
    (:instance ts-vnc-ready (env (ts-qn-env p prior))) (:instance ts-vnc-div-source-ready (env (ts-qn-env p prior)))
    (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers)
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p q) (prior (ts-row-state-after prior p)))
    (:instance ts-vnc-fields (env (ts-qn-env p prior))) ts-kwalk-cache-and-attention-clocks-preserve-the-registered-sum
    ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle)
  :in-theory (union-theories '(ts-vnc-model-p ts-vnc-coordinate ts-awalk-point ts-resreg-state-p ts-ff-frame-aux-p
    ts-qn-env ts-qn-bits-p ts-head-clock-state-after-uses-the-two-pin-bits nth car-cons cdr-cons
    (:e car) (:e cdr) (:e zp) (:e binary-+) (:e consp) (:e endp) (:e member-equal) (:e booleanp) (:e <) (:e equal))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-vnc-row-entry-p (row ell pos limit pins prior)
 (and (ts-vnc-domain 0 row ell pos limit)
      (ts-resreg-state-p (ts-vnc-coordinate 0 row ell pos limit) (nth 0 pins) prior)
      (let ((den (ts-ahead-word :sum 40 (logtail 3 row) prior)))
        (and (unsigned-byte-p 38 den) (posp den)))))
(defun ts-vnc-at (age row ell pos limit)
 (if (< age 128) (ts-vnc-coordinate age row ell pos limit)
   (ts-vnc-successor 127 row ell pos limit)))
(defun ts-vnc-prefix-p (n row ell pos limit pins prior)
 (and (ts-resreg-state-p (ts-vnc-at n row ell pos limit) (nth n pins) (ts-mp-state-at n pins prior))
      (implies (<= 2 n)
       (ts-hraw-read-p 52 row (nth 0 pins) (nth 1 pins) prior))))
(local (defthmd ts-vnc-unsigned-widths
 (implies (and (ts-vnc-domain 0 row ell pos limit) (natp n) (< n 128))
  (and (ts-vnc-domain n row ell pos limit) (natp (1+ n))
       (equal (ts-vnc-at (1+ n) row ell pos limit) (ts-vnc-successor n row ell pos limit))))
 :hints (("Goal" :in-theory (enable ts-vnc-domain ts-vnc-at ts-vnc-successor unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-vnc-next-state
 (implies (natp i)
   (equal (ts-mp-state-at (1+ i) pins prior) (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
                 :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-vnc-first-states
 (and (equal (ts-mp-state-at 0 pins prior) prior)
      (equal (ts-mp-state-at 1 pins prior) (ts-row-state-after prior (nth 0 pins)))
      (equal (ts-mp-state-at 2 pins prior)
             (ts-row-state-after (ts-row-state-after prior (nth 0 pins)) (nth 1 pins))))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 2 pins prior))
          :in-theory (union-theories '((:e zp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vnc-denominator-at-issue
 (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
               (ts-vnc-prefix-p 2 row ell pos limit pins prior))
   (and (unsigned-byte-p 40 (svex-eval (ts-vnd-denominator) (ts-mp-env-at 2 pins prior)))
        (< 0 (svex-eval (ts-vnd-denominator) (ts-mp-env-at 2 pins prior)))))
 :hints (("Goal" :use (
      (:instance ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head
        (pc 52) (r (nth 0 pins)) (h (nth 1 pins)) (issue (nth 2 pins)))
      (:instance bitops::unsigned-byte-p-incr (acl2::a 38) (acl2::b 40) (acl2::x (ts-ahead-word :sum 40 (logtail 3 row) prior))))
  :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnd-denominator ts-vnc-first-states
        ts-hraw-index ts-factor-rising-env ts-mp-env-at ts-qn-env posp (:e ts-hraw-bank) (:e ts-ahead-width)
        (:e natp) (:e zp) (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnc-first-two-live-clocks-read-the-original-head-denominator
 (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
       (ts-vnc-prefix-p 1 row ell pos limit pins prior)
       (ts-qn-bits-p (nth 0 pins)) (ts-qn-bits-p (nth 1 pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 0 pins prior)) 0)
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 1 pins prior)) 0))
   (ts-hraw-read-p 52 row (nth 0 pins) (nth 1 pins) prior))
 :hints (("Goal" :use (
   (:instance ts-vnc-the-normalization-state-establishes-the-physical-fetch-and-store-contacts
      (age 0) (env (ts-mp-env-at 0 pins prior)))
   (:instance ts-vnc-the-normalization-state-establishes-the-physical-fetch-and-store-contacts
      (age 1) (env (ts-mp-env-at 1 pins prior)))
   (:instance ts-vnc-unsigned-widths (n 1)))
 :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnc-at ts-vnc-first-states ts-resreg-state-p
     ts-mp-env-at ts-qn-env ts-hraw-read-p ts-factor-rising-env (:e zp) (:e natp) (:e bitp) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnc-prefix-base
 (implies (ts-vnc-row-entry-p row ell pos limit pins prior)
  (ts-vnc-prefix-p 0 row ell pos limit pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnc-at ts-vnc-first-states
        (:e <) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-vnc-prefix-advance
 (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
               (ts-vnc-prefix-p i row ell pos limit pins prior) (natp i) (< i 128)
               (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)
               (implies (equal i 1)
                (and (ts-qn-bits-p (nth 0 pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 0 pins prior)) 0))))
   (ts-vnc-prefix-p (1+ i) row ell pos limit pins prior))
 :hints (("Goal" :cases ((equal i 1) (equal i 2) (< i 2))
  :use (
    ts-vnc-denominator-at-issue ts-vnc-first-two-live-clocks-read-the-original-head-denominator
    (:instance ts-vnc-unsigned-widths (n i))
    (:instance ts-vnc-one-live-normalization-clock-advances-the-controller-and-preserves-the-engine-invariants
      (age i) (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
 :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnc-at ts-vnc-next-state ts-mp-env-at natp
      (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnc-live-first-clock
 (implies (and (natp n) (< 0 n) (ts-nc-live-window-p n pins prior))
  (and (ts-qn-bits-p (nth 0 pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at 0 pins prior)) 0)))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i 1)))
   :expand ((ts-nc-live-window-p 1 pins prior))
   :in-theory (union-theories '(natp (:e <) (:e binary-+) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-vnc-count (n) (if (zp n) 0 (1+ (ts-vnc-count (1- n))))))
(local (defthmd ts-vnc-index-of-previous-clock
 (implies (and (natp n) (not (zp n)) (<= n 128))
  (and (natp (1- n)) (< (1- n) 128) (<= (1- n) 128) (< 0 n) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable natp zp)))))
(defthmd ts-vnc-a-live-attention-row-and-its-original-head-sum-determine-all-divider-clocks
 (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
       (natp n) (<= n 128) (ts-nc-live-window-p n pins prior))
  (ts-vnc-prefix-p n row ell pos limit pins prior))
 :hints (("Goal" :induct (ts-vnc-count n)
   :in-theory (union-theories '((:induction ts-vnc-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-vnc-index-of-previous-clock ts-vnc-live-first-clock
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (i (1- n)))
     (:instance ts-vnc-prefix-advance (i (1- n))))
    :expand ((ts-nc-live-window-p n pins prior) (ts-nc-live-window-p 2 pins prior) (ts-nc-live-window-p 1 pins prior))
    :in-theory (union-theories '(natp zp (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ts-vnc-prefix-base)))

(defun ts-vnc-divider-phase-p (i env)
 (and (ts-factor-clock-p 52 i env)
   (cond ((equal i 2) (ts-vnd-request-p env))
         ((equal i 66) (and (ts-qn-running-p env) (equal (svex-eval (ts-slow-field nil :iteration nil) env) 63)))
         ((and (< 2 i) (< i 66)) (ts-qn-running-p env))
         ((and (< 66 i) (< i 127)) (ts-qn-hold-p env))
         ((equal i 127) (ts-vnd-retire-p env)) (t t))))

(local (fgl::def-fgl-thm ts-vnc-divider-op (equal (car (s14-progress-decode 52 (loghead 7 pos))) 9) :rule-classes nil))
(local (defthmd ts-vnc-divider-active
 (implies (unsigned-byte-p 7 pos) (ts-iter-model-active-p nil (ts-vnc-coordinate i row ell pos limit)))
 :hints (("Goal" :use ts-vnc-divider-op
   :in-theory (union-theories '(ts-iter-model-active-p ts-vnc-coordinate ts-awalk-point acl2::loghead-identity nth car-cons cdr-cons
      (:e endp) (:e zp) (:e binary-+) (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-vnc-divider-age-interval
 (implies (unsigned-byte-p 7 i)
  (and (implies (equal i 66) (equal (- i 3) 63))
       (implies (and (< 2 i) (<= i 66)) (and (not (< (- i 3) 0)) (< (- i 3) 64)))
       (implies (< 66 i) (not (< (- i 3) 64)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-vnc-divider-body-contacts
 (implies (and (unsigned-byte-p 7 pos)
      (equal (ts-body-state env) (ts-vnc-coordinate i row ell pos limit)))
   (and (ts-iter-model-active-p nil (ts-body-state env)) (equal (nth 3 (ts-body-state env)) i)))
 :hints (("Goal" :use (ts-vnc-divider-active) :in-theory (union-theories '(ts-vnc-coordinate ts-awalk-point nth car-cons cdr-cons (:e zp) (:e endp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-vnc-divider-current-phase
 (implies (and (unsigned-byte-p 7 i) (unsigned-byte-p 7 pos)
     (equal (ts-body-state env) (ts-vnc-coordinate i row ell pos limit))
     (ts-factor-clock-p 52 i env) (ts-iter-agrees-p nil env) (ts-div-safe-flags-p env))
   (ts-vnc-divider-phase-p i env))
 :hints (("Goal" :use (ts-vnc-divider-age-interval ts-vnc-divider-body-contacts)
    :in-theory (union-theories '(ts-vnc-divider-phase-p ts-vnd-request-p ts-vnd-retire-p ts-factor-clock-p ts-qn-running-p ts-qn-hold-p
     ts-iter-agrees-p ts-iter-consistent-p acl2::m5d-slow-age-status ts-slow-state ts-div-safe-flags-p
     ts-slow-field ts-slow-name ts-slow-width ts-engine-core-bit ts-div-flag ts-vnc-coordinate ts-awalk-point nth car-cons cdr-cons
     (:e member-equal) (:e endp) (:e zp) (:e consp) (:e cons) (:e car) (:e cdr) (:e equal) (:e <) (:e binary-+))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-vnc-live-clock-arithmetic
 (implies (and (natp i) (< i 128))
  (and (natp (1+ i)) (<= (1+ i) 128) (equal (1- (1+ i)) i)))
 :hints (("Goal" :in-theory (enable natp)))))
(local (defthmd ts-vnc-live-clock-index
 (implies (and (natp i) (< i 128) (ts-nc-live-window-p 128 pins prior))
  (and (ts-qn-bits-p (nth i pins))
       (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)
       (ts-nc-live-window-p i pins prior)))
 :hints (("Goal" :use (ts-vnc-live-clock-arithmetic
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 128))
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 128) (i (1+ i))))
  :expand ((ts-nc-live-window-p (1+ i) pins prior))
  :in-theory (union-theories '(natp zp (:e <) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-vnc-each-of-the-128-row-clocks-supplies-its-memory-and-divider-contacts
 (let ((env (ts-mp-env-at i pins prior)))
  (implies (and (ts-vnc-row-entry-p row ell pos limit pins prior)
       (ts-nc-live-window-p 128 pins prior) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p 52 i env) (ts-qa-clock-p env)
     (ts-vnc-divider-phase-p i env)
     (implies (bitp i)
       (and (ts-hraw-clock-p 52 i row env) (ts-ard-clock-p :normalize 52 i row 0 0 env)))
     (implies (equal i 127) (ts-aw-addr-p 52 row 0 0 env))
     (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at i pins prior))))))
 :hints (("Goal" :use (ts-vnc-live-clock-index (:instance ts-vnc-unsigned-widths (n i))
     (:instance ts-vnc-a-live-attention-row-and-its-original-head-sum-determine-all-divider-clocks (n i))
     (:instance ts-vnc-the-normalization-state-establishes-the-physical-fetch-and-store-contacts (age i) (env (ts-mp-env-at i pins prior)))
     (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     (:instance ts-vnc-divider-current-phase (env (ts-mp-env-at i pins prior))))
  :in-theory (union-theories '(ts-vnc-row-entry-p ts-vnc-prefix-p ts-vnc-at ts-vnc-domain ts-rwalk-domain
     ts-resreg-state-p ts-ff-frame-aux-p ts-mp-env-at (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
