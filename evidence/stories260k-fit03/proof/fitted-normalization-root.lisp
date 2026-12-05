; Exact fitted integer square root for all three normalization sites of the temperature-1 chip.
(in-package "SV")
(include-book "fitted-normalization-input" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "root-domain" :dir :fit14-health :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Fit03 register paths and pin-qualified comparisons at the three square-root instructions.
(defun ts-sq-reg-width (field) (case field (:shift 46) (:rem 45) (otherwise 23)))
(defun ts-sq-path (field)
 (case field (:shift '("core" "root" . "radicand_shift_q")) (:rem '("core" "root" . "remainder_q"))
   (:root '("core" "root" . "root_q")) (otherwise '("core" . "root_value"))))
(defun ts-sq-reg (field next) (ts-launch-word (ts-sq-reg-width field) (ts-sq-path field) next))
(assert-event (and (ts-head-weight-path-compatible-p (ts-sq-path :shift)) (ts-head-weight-path-compatible-p (ts-sq-path :rem))
    (ts-head-weight-path-compatible-p (ts-sq-path :root)) (ts-head-weight-path-compatible-p (ts-sq-path :answer))))
(defun ts-sq-instruction (age)
 (svex-call 'bitor (list (ts-factor-cursor 5 age)
                         (svex-call 'bitor (list (ts-factor-cursor 62 age) (ts-factor-cursor 93 age))))))
(defun ts-sq-input () (s14-public-limit-term 45 (ts-mp-den nil nil)))
(defun ts-sq-pair ()
 (svex-call 'partsel (list 44 2 (ts-sq-reg :shift nil))))
(defun ts-sq-wide ()
 (svex-call 'concat (list 2 (ts-sq-pair) (ts-sq-reg :rem nil))))
(defun ts-sq-trial ()
 (svex-call 'concat (list 2 1 (ts-sq-reg :root nil))))
(defun ts-sq-bit ()
 (ts-slow-select (m5d-vg-test '< (ts-sq-wide) (ts-sq-trial)) 0 1))
(defun ts-sq-tick (field)
 (case field
   (:shift (s14-public-limit-term 46 (svex-call 'concat (list 2 0 (ts-sq-reg :shift nil)))))
   (:rem (s14-public-limit-term 45 (ts-slow-select (ts-sq-bit)
            (svex-call 'b- (list (ts-sq-wide) (ts-sq-trial))) (ts-sq-wide))))
   (otherwise (s14-public-limit-term 23 (svex-call 'concat (list 1 (ts-sq-bit) (ts-sq-reg :root nil)))))))
(defun ts-sq-digit-enable ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-control-cancel-form) 0)
     (m5d-vg-test '=== (ts-slow-field t :busy nil) 1)
     (m5d-vg-test '=== (ts-slow-field t :valid nil) 0)
     (ts-product-clock-guard-defined '(46 45 23)
         (list (ts-sq-reg :shift nil) (ts-sq-reg :rem nil) (ts-sq-reg :root nil))))))
(defun ts-sq-enable (kind)
 (case kind
   (:fetch (m5d-vg-all (list (ts-sq-instruction 0) (ts-head-clock-sized 48 (ts-mp-den t nil)))))
   (:hold-input (m5d-vg-all (list (ts-sq-instruction 1) (ts-head-clock-sized 48 (ts-mp-den nil nil)))))
   (:issue (m5d-vg-all (list (ts-sq-instruction 2) (ts-head-clock-sized 48 (ts-mp-den nil nil))
       ; The model computes 10737 + 256 times the sum of squares at each RMS site.
       (m5d-vg-test '=== (s14-public-limit-term 1 (ts-mp-den nil nil)) 1)
       (m5d-vg-test '=== (ts-slow-field t :busy nil) 0) (m5d-vg-test '=== (ts-slow-field t :valid nil) 0))))
   (:tick (ts-sq-digit-enable))
   (:final (m5d-vg-all (list (ts-sq-digit-enable) (m5d-vg-test '=== (ts-slow-field t :iteration nil) 22))))
   (:held (m5d-vg-all (list (m5d-vg-test '=== (ts-control-cancel-form) 0) (m5d-vg-test '=== (ts-slow-field t :busy nil) 0)
     (m5d-vg-test '=== (ts-slow-field t :valid nil) 1) (ts-head-clock-sized 7 (ts-launch-observe :age))
     (m5d-vg-test '< 25 (ts-launch-observe :age)) (m5d-vg-test '< (ts-launch-observe :age) 127)
     (ts-head-clock-sized 23 (ts-sq-reg :answer nil)))))
   (otherwise (m5d-vg-all (list (ts-sq-instruction 127) (m5d-vg-test '=== (ts-slow-field t :valid nil) 1)
     (ts-head-clock-sized 23 (ts-sq-reg :answer nil)))))))
(defun ts-sq-side (kind field actual)
 (case kind (:fetch (if actual (ts-mp-den nil t) (ts-mp-den t nil)))
            (:hold-input (ts-mp-den nil actual))
            (:store (if actual (ts-mp-den t t) (ts-sq-reg :answer nil)))
            (:held (ts-sq-reg :answer actual))
            (otherwise (cond (actual (ts-sq-reg field t))
               ((eq kind :issue) (if (eq field :shift) (ts-sq-input) 0))
               (t (ts-sq-tick field))))))
(defun ts-sq-guarded (kind field actual)
 (ts-qd-selected (ts-sq-enable kind) (ts-sq-side kind field actual)))
(defun ts-sq-check (kind field name state)
 (declare (xargs :mode :program :stobjs state))
 (b* ((lhs (ts-sq-guarded kind field t)) (rhs (ts-sq-guarded kind field nil))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil))
      (checked (acl2::packn-pos (list name '-checked) name)))
  (value `(progn
   (local (defthmd ,checked (equal (svex-eval (ts-sq-guarded ',kind ',field t) env)
                                   (svex-eval (ts-sq-guarded ',kind ',field nil) env))
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
         (lhs (ts-sq-guarded ',kind ',field t)) (rhs (ts-sq-guarded ',kind ',field nil)) (masks nil) (proof ',pf)))
         :in-theory (union-theories '((:e ts-sq-guarded) (:e s14-public-bit-difference)
           (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment (:e equal))
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
   (defthmd ,name
    (implies (equal (svex-eval (ts-sq-enable ',kind) env) 1)
       (equal (svex-eval (ts-sq-side ',kind ',field t) env) (svex-eval (ts-sq-side ',kind ',field nil) env)))
    :hints (("Goal" :use (,checked
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-sq-enable ',kind)) (rhs (ts-sq-side ',kind ',field t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-sq-enable ',kind)) (rhs (ts-sq-side ',kind ',field nil))))
         :in-theory (union-theories '(ts-sq-guarded ts-qd-selected) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))))

(make-event (ts-sq-check :fetch :operand 'ts-sq-fitted-fetch-operand state))
(make-event (ts-sq-check :hold-input :operand 'ts-sq-fitted-hold-input-operand state))
(make-event (ts-sq-check :issue :shift 'ts-sq-fitted-issue-shift state))
(make-event (ts-sq-check :issue :rem 'ts-sq-fitted-issue-rem state))
(make-event (ts-sq-check :issue :root 'ts-sq-fitted-issue-root state))
(make-event (ts-sq-check :issue :answer 'ts-sq-fitted-issue-answer state))
(make-event (ts-sq-check :tick :shift 'ts-sq-fitted-tick-shift state))
(make-event (ts-sq-check :tick :rem 'ts-sq-fitted-tick-rem state))
(make-event (ts-sq-check :tick :root 'ts-sq-fitted-tick-root state))
(make-event (ts-sq-check :final :answer 'ts-sq-fitted-final-answer state))
(make-event (ts-sq-check :held :answer 'ts-sq-fitted-held-answer state))
(make-event (ts-sq-check :store :answer 'ts-sq-fitted-store-answer state))

; Relate the selected fitted datapath to the established radix-four square-root proof.
; Every RMS radicand is 10737 + 256*s, whose low bit is one.
(fgl::def-fgl-thm ts-rad-rms-input-is-always-odd
  (let ((ss (loghead 37 sum-of-squares)))
    (equal (loghead 1 (+ 10737 (* 256 ss))) 1))
  :rule-classes nil)

(local (defthmd ts-rad-known-comparison
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-rad-select-on-a-bit
 (implies (bitp (svex-eval test env))
   (equal (svex-eval (ts-slow-select test yes no) env)
          (if (equal (svex-eval test env) 1) (svex-eval yes env) (svex-eval no env))))
 :hints (("Goal"
          :in-theory (enable bitp ts-slow-select svex-eval svexlist-eval svex-apply 4vec-? 3vec-?)))))
(local (defthmd ts-rad-subtract-words
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
     (equal (svex-eval (svex-call 'b- (list a b)) env) (- (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-minus 4vec-p-when-integerp)))))

(defun ts-rad-digit (shift remn root)
 (let* ((pair (loghead 2 (logtail 44 shift)))
        (wide (logapp 2 pair remn)) (trial (logapp 2 1 root))
        (take (if (< wide trial) 0 1)))
    (list (loghead 46 (logapp 2 0 shift))
          (loghead 45 (if (equal take 1) (- wide trial) wide))
          (loghead 23 (logapp 1 take root)))))
(fgl::def-fgl-thm ts-rad-digit-uses-the-proved-square-root-recurrence
 (let* ((a (loghead 46 shift)) (b (loghead 45 remn)) (c (loghead 23 root))
        (next (s14-root-push (list a b c))))
    (equal (ts-rad-digit a b c) (list (car next) (loghead 45 (cadr next)) (caddr next))))
 :rule-classes nil)

(defun ts-rad-state (next env)
 (list (svex-eval (ts-sq-reg :shift next) env) (svex-eval (ts-sq-reg :rem next) env)
       (svex-eval (ts-sq-reg :root next) env)))
(defun ts-rad-data-p (ds)
 (and (unsigned-byte-p 46 (car ds)) (unsigned-byte-p 45 (cadr ds)) (unsigned-byte-p 23 (caddr ds))))
(defun ts-rad-component (field ds) (case field (:shift (car ds)) (:rem (cadr ds)) (otherwise (caddr ds))))
(defthmd ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step
 (let ((s (ts-rad-state nil env)))
 (implies (and (member-equal field '(:shift :rem :root :answer)) (ts-rad-data-p s))
     (equal (svex-eval (ts-sq-tick field) env)
            (ts-rad-component field (ts-rad-digit (car s) (cadr s) (caddr s))))))
 :hints (("Goal" :cases ((eq field :shift) (eq field :rem))
      :in-theory (union-theories
        '(ts-rad-data-p ts-rad-state ts-rad-digit ts-rad-component ts-sq-tick ts-sq-bit ts-sq-wide ts-sq-trial ts-sq-pair
          ts-rad-known-comparison ts-rad-select-on-a-bit ts-rad-subtract-words
          ts-draw-known-slice-is-loghead-of-logtail ts-rng-concat-on-integers ts-rng-width-on-an-integer
          ts-row-eval-of-integer acl2::unsigned-byte-p-forward
          (:t loghead) (:t logtail) (:t logapp) bitp natp member-equal endp car-cons cdr-cons
          (:e natp) (:e integerp) (:e equal) (:e car) (:e cdr) (:e consp) (:e endp) (:e member-equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Transport words between the state update and the next physical rising-edge observation.
; A registered word in the checked, pin-specialized rising transition is the
; word observed at the next clock, independently of its next input pins.
(defthmd ts-rad-a-physical-state-word-follows-one-clock
 (implies (and (ts-head-weight-path-compatible-p path) (natp width) (ts-qn-bits-p p))
     (equal (svex-eval (ts-launch-word width path nil) (ts-factor-rising-env p q prior))
            (svex-eval (ts-launch-word width path t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name path) (rst (car p)) (rx (cadr p))))
   :in-theory (union-theories '(ts-factor-rising-env ts-qn-bits-p ts-qn-env ts-launch-word s14-public-limit-term
      ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
      ts-row-state-after ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding ts-head-weight-path-compatible-p
      svex-env-lookup-of-append svar-fix-when-svar-p mv-nth car-cons cdr-cons (:e natp) (:e integerp)
      (:e mv-nth) (:e equal) (:e car) (:e cdr)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rad-the-root-registers-follow-the-physical-clock
 (implies (and (member-equal field '(:shift :rem :root :answer)) (ts-qn-bits-p p))
    (equal (svex-eval (ts-sq-reg field nil) (ts-factor-rising-env p q prior))
           (svex-eval (ts-sq-reg field t) (ts-qn-env p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-sq-reg ts-rad-a-physical-state-word-follows-one-clock
     (:e ts-head-weight-path-compatible-p) (:e ts-sq-reg-width) (:e ts-sq-path) (:e natp)
     member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rad-every-mathematical-digit-is-a-triple
 (equal (list (car (s14-root-digits i rad)) (cadr (s14-root-digits i rad)) (caddr (s14-root-digits i rad))) (s14-root-digits i rad))
 :hints (("Goal" :expand ((s14-root-digits i rad)) :in-theory (enable s14-root-push) :do-not-induct t))))
(local (defthmd ts-rad-next-digit
 (implies (natp i) (equal (s14-root-digits (1+ i) rad) (s14-root-push (s14-root-digits i rad))))
 :hints (("Goal" :expand ((s14-root-digits (1+ i) rad)) :in-theory (disable s14-root-push s14-root-digits) :do-not-induct t))))
(defthmd ts-rad-mathematical-digits-fit-the-physical-registers
 (implies (and (natp i) (<= i 23) (unsigned-byte-p 45 rad))
          (ts-rad-data-p (s14-root-digits i rad)))
 :hints (("Goal" :use (s14-root-invariant-at-every-digit)
   :in-theory (e/d (ts-rad-data-p s14-root-invariant s14-root-shift bitops::unsigned-byte-p-incr)
                   (s14-root-digits unsigned-byte-p loghead ash)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rad-the-next-physical-digit-is-the-whole-mathematical-triple
 (let* ((words (s14-root-digits i rad))
        (next (ts-rad-digit (car words) (cadr words) (caddr words))))
 (implies (and (natp i) (< i 23) (unsigned-byte-p 45 rad))
    (equal next (s14-root-digits (1+ i) rad))))
 :hints (("Goal" :use (ts-rad-next-digit ts-rad-mathematical-digits-fit-the-physical-registers
     (:instance ts-rad-mathematical-digits-fit-the-physical-registers (i (1+ i)))
     (:instance ts-rad-every-mathematical-digit-is-a-triple (i (1+ i)))
     (:instance ts-rad-digit-uses-the-proved-square-root-recurrence
       (shift (car (s14-root-digits i rad))) (remn (cadr (s14-root-digits i rad))) (root (caddr (s14-root-digits i rad)))))
    :in-theory (union-theories '(ts-rad-data-p ts-rad-every-mathematical-digit-is-a-triple
       acl2::loghead-identity natp (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rad-the-issued-radicand-initializes-the-mathematical-scan
 (let ((env (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior)))
  (implies (and (ts-qn-bits-p p) (equal (svex-eval (ts-sq-enable :issue) env) 1)
          (unsigned-byte-p 45 rad) (equal (svex-eval (ts-mp-den nil nil) env) rad))
    (equal (ts-rad-state nil after) (s14-root-digits 0 rad))))
 :hints (("Goal" :use ((:instance ts-sq-fitted-issue-shift (env (ts-qn-env p prior)))
                       (:instance ts-sq-fitted-issue-root (env (ts-qn-env p prior)))
                       (:instance ts-sq-fitted-issue-rem (env (ts-qn-env p prior))))
   :expand ((s14-root-digits 0 rad))
   :in-theory (union-theories '(ts-rad-state ts-sq-side ts-rad-the-root-registers-follow-the-physical-clock ts-sq-input
       ts-rng-width-on-an-integer ts-row-eval-of-integer acl2::unsigned-byte-p-forward acl2::loghead-identity
       (:e member-equal) (:e zp) (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-rad-the-running-datapath-installs-the-next-digit
 (let* ((env (ts-qn-env p prior)) (s (ts-rad-state nil env)) (after (ts-factor-rising-env p q prior)))
 (implies (and (ts-qn-bits-p p) (equal (svex-eval (ts-sq-enable :tick) env) 1) (ts-rad-data-p s))
   (equal (ts-rad-state nil after) (ts-rad-digit (car s) (cadr s) (caddr s)))))
 :hints (("Goal" :use ((:instance ts-sq-fitted-tick-shift (env (ts-qn-env p prior)))
                       (:instance ts-sq-fitted-tick-rem (env (ts-qn-env p prior)))
                       (:instance ts-sq-fitted-tick-root (env (ts-qn-env p prior)))
                       (:instance ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step (env (ts-qn-env p prior)) (field :shift))
                       (:instance ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step (env (ts-qn-env p prior)) (field :rem))
                       (:instance ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step (env (ts-qn-env p prior)) (field :root)))
   :expand ((ts-rad-state nil (ts-factor-rising-env p q prior)))
   :in-theory (union-theories '(ts-rad-digit ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step ts-sq-side ts-rad-component ts-rad-the-root-registers-follow-the-physical-clock
             (:e member-equal) (:e equal) car-cons cdr-cons)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Prove the digit invariant through all 23 physical clocks.
(local (defthmd ts-rad-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-rad-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(defun ts-rad-running-p (env)
 (and (equal (svex-eval (ts-control-cancel-form) env) 0)
      (equal (svex-eval (ts-slow-field t :busy nil) env) 1)
      (equal (svex-eval (ts-slow-field t :valid nil) env) 0)))
(local (defthmd ts-rad-running-data-enables-the-checked-physical-word
 (implies (and (ts-rad-running-p env) (ts-rad-data-p (ts-rad-state nil env)))
   (and (equal (svex-eval (ts-sq-enable :tick) env) 1)
        (implies (equal (svex-eval (ts-slow-field t :iteration nil) env) 22)
                 (equal (svex-eval (ts-sq-enable :final) env) 1))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-running-p ts-rad-data-p ts-rad-state
    ts-sq-enable ts-sq-digit-enable ts-rad-known-equality m5d-vg-all ts-rad-eval-bitand
    ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
    ts-row-eval-of-integer unsigned-byte-p integer-range-p bitp (:e expt) (:e integerp) (:e natp)
    (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-rad-matches (i rad pin prior)
 (equal (ts-rad-state nil (ts-qn-env pin prior)) (s14-root-digits i rad)))
(defthmd ts-rad-one-running-clock-preserves-the-square-root-invariant
 (implies (and (natp i) (< i 23) (unsigned-byte-p 45 rad) (ts-qn-bits-p p)
               (ts-rad-running-p (ts-qn-env p prior)) (ts-rad-matches i rad p prior))
    (ts-rad-matches (1+ i) rad q (ts-row-state-after prior p)))
 :hints (("Goal" :use (ts-rad-the-next-physical-digit-is-the-whole-mathematical-triple
    ts-rad-the-running-datapath-installs-the-next-digit ts-rad-mathematical-digits-fit-the-physical-registers
    (:instance ts-rad-running-data-enables-the-checked-physical-word (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-rad-matches ts-factor-rising-env (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-rad-running-pins-p (pins prior)
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (ts-rad-running-p (ts-qn-env (car pins) prior))
       (ts-rad-running-pins-p (cdr pins) (ts-row-state-after prior (car pins))))))
(local (defthmd ts-rad-positive-window-has-one-fewer-remaining-clock
 (implies (and (natp i) (consp pins) (equal (+ i (len pins)) 22))
    (and (< i 22) (natp (1+ i)) (equal (+ (1+ i) (len (cdr pins))) 22)))
 :hints (("Goal" :expand (len pins) :in-theory (enable natp) :do-not-induct t))))
(local (defthm ts-rad-start-of-an-empty-window-is-the-last-digit
 (implies (and (natp i) (not (consp pins)) (equal (+ i (len pins)) 22)) (equal i 22))
 :rule-classes nil :hints (("Goal" :in-theory (enable len natp) :do-not-induct t))))

(defthmd ts-rad-the-first-twenty-two-physical-digits-reach-the-proved-state
 (implies (and (natp i) (equal (+ i (len pins)) 22) (unsigned-byte-p 45 rad)
       (ts-rad-running-pins-p pins prior) (ts-rad-matches i rad (car (append pins future)) prior))
    (ts-rad-matches 22 rad (car future) (ts-row-replay pins prior)))
 :hints (("Goal" :induct (ts-qn-progress-induct i pins prior)
      :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-rad-running-pins-p ts-row-replay binary-append endp
         car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
    ("Subgoal *1/1" :use (ts-rad-start-of-an-empty-window-is-the-last-digit))
    ("Subgoal *1/2" :use (ts-rad-positive-window-has-one-fewer-remaining-clock
        (:instance ts-rad-one-running-clock-preserves-the-square-root-invariant (p (car pins)) (q (car (append (cdr pins) future)))))
      :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rad-third-word-is-nth-two
 (equal (caddr x) (nth 2 x)) :hints (("Goal" :in-theory (enable nth)))))
(defthmd ts-rad-the-last-digit-installs-the-reference-square-root
 (let ((env (ts-qn-env p prior)))
 (implies (and (ts-qn-bits-p p) (unsigned-byte-p 45 rad) (ts-rad-running-p env)
        (equal (svex-eval (ts-slow-field t :iteration nil) env) 22) (ts-rad-matches 22 rad p prior))
   (equal (svex-eval (ts-sq-reg :answer nil) (ts-factor-rising-env p q prior))
          (acl2::tp-value :isqrt (list (list :immediate rad))))))
 :hints (("Goal" :use ((:instance ts-rad-mathematical-digits-fit-the-physical-registers (i 22))
                  (:instance ts-rad-running-data-enables-the-checked-physical-word (env (ts-qn-env p prior)))
                  (:instance ts-sq-fitted-final-answer (env (ts-qn-env p prior)))
                  (:instance ts-rad-evaluating-a-fitted-digit-performs-the-numerical-step (field :answer) (env (ts-qn-env p prior)))
                  (:instance ts-rad-the-next-physical-digit-is-the-whole-mathematical-triple (i 22))
                  s14-23-digits-equal-the-pilot-reference)
      :in-theory (union-theories '(ts-rad-matches ts-sq-side ts-rad-component ts-rad-the-root-registers-follow-the-physical-clock
                ts-rad-third-word-is-nth-two (:e member-equal) (:e <) (:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))

; Check input capture, retention and writeback on the qualifying control states.
(defun ts-rad-site-p (age env)
 (and (member-equal (svex-eval (ts-launch-observe :pc) env) '(5 62 93))
      (equal (svex-eval (ts-launch-observe :age) env) age)
      (equal (svex-eval (ts-launch-observe :busy) env) 1)
      (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-control-cancel-form) env) 0)))
(local (defthmd ts-rad-live-site-selects-a-square-root-instruction
 (implies (and (natp age) (ts-rad-site-p age env))
          (equal (svex-eval (ts-sq-instruction age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-site-p ts-sq-instruction ts-factor-cursor m5d-vg-all
       ts-rad-eval-bitand ts-rad-known-equality ts-row-eval-of-integer svex-eval-of-svex-call svexlist-eval svex-apply
       4veclist-fix 4veclist-nth-safe-of-cons 4vec-fix-of-4vec return-type-of-svex-eval.val
       member-equal natp car-cons cdr-cons (:e member-equal) (:e fnsym-fix) (:e 4vec-bitor) (:e 4vec-bitand)
       (:e 4vec-fix) (:e zp) (:e <) (:e integerp) (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-rad-issue-p (env)
 (and (ts-rad-site-p 2 env) (equal (svex-eval (ts-slow-field t :busy nil) env) 0)
                            (equal (svex-eval (ts-slow-field t :valid nil) env) 0)))
(defun ts-rad-hold-p (env)
 (let ((age (svex-eval (ts-launch-observe :age) env)))
  (and (equal (svex-eval (ts-control-cancel-form) env) 0) (equal (svex-eval (ts-slow-field t :busy nil) env) 0)
       (equal (svex-eval (ts-slow-field t :valid nil) env) 1) (unsigned-byte-p 7 age) (< 25 age) (< age 127))))
(defun ts-rad-store-p (env)
 (and (ts-rad-site-p 127 env) (equal (svex-eval (ts-slow-field t :valid nil) env) 1)))
(local (defthmd ts-rad-site-gates-on-numerical-operands
 (let ((source (svex-eval (ts-mp-den t nil) env)) (operand (svex-eval (ts-mp-den nil nil) env))
       (answer (svex-eval (ts-sq-reg :answer nil) env)))
   (and (implies (and (ts-rad-site-p 0 env) (unsigned-byte-p 48 source))
                 (equal (svex-eval (ts-sq-enable :fetch) env) 1))
        (implies (and (ts-rad-site-p 1 env) (unsigned-byte-p 48 operand))
                 (equal (svex-eval (ts-sq-enable :hold-input) env) 1))
        (implies (and (ts-rad-issue-p env) (unsigned-byte-p 48 operand) (equal (loghead 1 operand) 1))
                 (equal (svex-eval (ts-sq-enable :issue) env) 1))
        (implies (and (ts-rad-hold-p env) (unsigned-byte-p 23 answer))
                 (equal (svex-eval (ts-sq-enable :held) env) 1))
        (implies (and (ts-rad-store-p env) (unsigned-byte-p 23 answer))
                 (equal (svex-eval (ts-sq-enable :store) env) 1))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-hold-p ts-rad-store-p ts-rad-issue-p ts-rad-live-site-selects-a-square-root-instruction
    ts-sq-enable ts-rad-known-equality ts-rad-known-comparison ts-rad-eval-bitand m5d-vg-all
    ts-product-clock-defined-size-makes-the-test-true ts-rng-width-on-an-integer acl2::unsigned-byte-p-forward
    ts-row-eval-of-integer (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rad-input-and-denominator-registers-follow-the-physical-clock
 (implies (ts-qn-bits-p p)
    (equal (svex-eval (ts-mp-den source nil) (ts-factor-rising-env p q prior))
           (svex-eval (ts-mp-den source t) (ts-qn-env p prior))))
 :hints (("Goal" :cases (source)
          :in-theory (union-theories '(ts-mp-den ts-rad-a-physical-state-word-follows-one-clock
              (:e ts-head-weight-path-compatible-p) (:e natp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))
(defun ts-rad-value (pin prior) (svex-eval (ts-mp-den t nil) (ts-qn-env pin prior)))
(defun ts-rad-operand (pin prior) (svex-eval (ts-mp-den nil nil) (ts-qn-env pin prior)))
(defun ts-rad-answer (pin prior) (svex-eval (ts-sq-reg :answer nil) (ts-qn-env pin prior)))
(local (defthmd ts-rad-fetch-clock-loads-the-radicand
 (implies (and (ts-qn-bits-p p) (ts-rad-site-p 0 (ts-qn-env p prior)) (unsigned-byte-p 48 (ts-rad-value p prior)))
    (equal (ts-rad-operand q (ts-row-state-after prior p)) (ts-rad-value p prior)))
 :hints (("Goal" :use ((:instance ts-sq-fitted-fetch-operand (env (ts-qn-env p prior)))
                      (:instance ts-rad-input-and-denominator-registers-follow-the-physical-clock (source nil)))
     :in-theory (union-theories '(ts-rad-value ts-rad-operand ts-sq-side ts-factor-rising-env ts-rad-site-gates-on-numerical-operands) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rad-next-clock-holds-the-fetched-radicand
 (implies (and (ts-qn-bits-p p) (ts-rad-site-p 1 (ts-qn-env p prior)) (unsigned-byte-p 48 (ts-rad-operand p prior)))
    (equal (ts-rad-operand q (ts-row-state-after prior p)) (ts-rad-operand p prior)))
 :hints (("Goal" :use ((:instance ts-sq-fitted-hold-input-operand (env (ts-qn-env p prior)))
                      (:instance ts-rad-input-and-denominator-registers-follow-the-physical-clock (source nil)))
     :in-theory (union-theories '(ts-rad-operand ts-sq-side ts-factor-rising-env ts-rad-site-gates-on-numerical-operands) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rad-first-two-clocks-carry-the-input-radicand-to-issue
 (let* ((post (ts-row-state-after prior p)) (issue (ts-row-state-after post q)))
   (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-rad-site-p 0 (ts-qn-env p prior)) (ts-rad-site-p 1 (ts-qn-env q post))
                 (unsigned-byte-p 48 (ts-rad-value p prior)))
       (equal (ts-rad-operand r issue) (ts-rad-value p prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-next-clock-holds-the-fetched-radicand ts-rad-fetch-clock-loads-the-radicand)
                                              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-rad-reference-result-has-23-bits
 (implies (unsigned-byte-p 45 rad) (unsigned-byte-p 23 (acl2::tp-value :isqrt (list (list :immediate rad)))))
 :hints (("Goal" :use (s14-23-digits-equal-the-pilot-reference (:instance ts-rad-mathematical-digits-fit-the-physical-registers (i 23)))
    :in-theory (union-theories '(ts-rad-data-p ts-rad-third-word-is-nth-two (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rad-a-waiting-clock-retains-the-root
 (implies (and (ts-qn-bits-p p) (ts-rad-hold-p (ts-qn-env p prior)) (unsigned-byte-p 23 (ts-rad-answer p prior)))
   (equal (ts-rad-answer q (ts-row-state-after prior p)) (ts-rad-answer p prior)))
 :hints (("Goal" :use ((:instance ts-sq-fitted-held-answer (env (ts-qn-env p prior)))
                      (:instance ts-rad-the-root-registers-follow-the-physical-clock (field :answer)))
   :in-theory (union-theories '(ts-rad-site-gates-on-numerical-operands ts-rad-answer ts-sq-side ts-factor-rising-env (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-rad-holds-p (pins prior)
 (if (endp pins) t (and (ts-qn-bits-p (car pins)) (ts-rad-hold-p (ts-qn-env (car pins) prior))
    (ts-rad-holds-p (cdr pins) (ts-row-state-after prior (car pins))))))
(defthmd ts-rad-the-root-is-held-until-writeback
 (let ((initial (ts-rad-answer (car (append pins (list next))) prior)))
  (implies (and (ts-rad-holds-p pins prior) (unsigned-byte-p 23 initial))
    (equal (ts-rad-answer next (ts-row-replay pins prior)) initial)))
 :hints (("Goal" :induct (ts-row-replay pins prior)
      :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-rad-holds-p binary-append endp
           car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)))
     ("Subgoal *1/2" :use ((:instance ts-rad-a-waiting-clock-retains-the-root (p (car pins)) (q (car (append (cdr pins) (list next))))))
       :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rad-writeback-replaces-the-denominator-with-the-answer
 (implies (and (ts-qn-bits-p p) (ts-rad-store-p (ts-qn-env p prior)) (unsigned-byte-p 23 (ts-rad-answer p prior)))
   (equal (ts-rad-value q (ts-row-state-after prior p)) (ts-rad-answer p prior)))
 :hints (("Goal" :use ((:instance ts-sq-fitted-store-answer (env (ts-qn-env p prior)))
                      (:instance ts-rad-input-and-denominator-registers-follow-the-physical-clock (source t)))
   :in-theory (union-theories '(ts-rad-site-gates-on-numerical-operands ts-rad-value ts-rad-answer ts-sq-side ts-factor-rising-env) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Compose all 128 rising edges, from operand fetch to denominator writeback.
(local (defthmd ts-rad-input-fits-operand
 (implies (unsigned-byte-p 45 rad) (unsigned-byte-p 48 rad))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-rad-issuing-establishes-digit-zero
 (let ((rad (ts-rad-operand p prior)))
  (implies (and (ts-qn-bits-p p) (ts-rad-issue-p (ts-qn-env p prior))
             (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
    (ts-rad-matches 0 rad q (ts-row-state-after prior p))))
 :hints (("Goal" :use ((:instance ts-rad-the-issued-radicand-initializes-the-mathematical-scan
                          (rad (ts-rad-operand p prior))))
   :in-theory (union-theories '(ts-rad-matches ts-factor-rising-env ts-rad-operand ts-rad-input-fits-operand
         ts-rad-site-gates-on-numerical-operands) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-rad-digit-window-p (issue digits terminal prior)
 (let* ((started (ts-row-state-after prior issue)) (last (ts-row-replay digits started)) (env (ts-qn-env terminal last)))
  (and (ts-qn-bits-p issue) (ts-rad-issue-p (ts-qn-env issue prior))
       (equal (len digits) 22) (ts-rad-running-pins-p digits started)
       (ts-qn-bits-p terminal) (ts-rad-running-p env) (equal (svex-eval (ts-slow-field t :iteration nil) env) 22))))
(defun ts-rad-completed (issue digits terminal prior)
 (ts-row-state-after (ts-row-replay digits (ts-row-state-after prior issue)) terminal))
(defthmd ts-rad-all-twenty-three-physical-digits-give-the-integer-square-root
 (let ((rad (ts-rad-operand issue prior)))
  (implies (and (ts-rad-digit-window-p issue digits terminal prior)
                (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
     (equal (ts-rad-answer q (ts-rad-completed issue digits terminal prior))
            (acl2::tp-value :isqrt (list (list :immediate rad))))))
 :hints (("Goal" :use ((:instance ts-rad-issuing-establishes-digit-zero (p issue) (q (car (append digits (list terminal)))))
     (:instance ts-rad-the-first-twenty-two-physical-digits-reach-the-proved-state (i 0) (pins digits)
        (rad (ts-rad-operand issue prior)) (future (list terminal)) (prior (ts-row-state-after prior issue)))
     (:instance ts-rad-the-last-digit-installs-the-reference-square-root (p terminal) (rad (ts-rad-operand issue prior))
         (prior (ts-row-replay digits (ts-row-state-after prior issue)))))
   :in-theory (union-theories '(ts-rad-digit-window-p ts-rad-answer ts-rad-completed ts-factor-rising-env
       acl2::unicity-of-0 fix (:t len) car-cons cdr-cons (:e natp) (:e integerp) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rad-window-p (read hold issue digits terminal held store prior)
 (let* ((loaded (ts-row-state-after prior read)) (ready (ts-row-state-after loaded hold))
        (answered (ts-rad-completed issue digits terminal ready)) (retiring (ts-row-replay held answered)))
   (and (ts-qn-bits-p read) (ts-qn-bits-p hold)
        (ts-rad-site-p 0 (ts-qn-env read prior)) (ts-rad-site-p 1 (ts-qn-env hold loaded))
        (ts-rad-digit-window-p issue digits terminal ready)
        (equal (len held) 101) (ts-rad-holds-p held answered)
        (ts-qn-bits-p store) (ts-rad-store-p (ts-qn-env store retiring)))))
(defun ts-rad-window-pins (read hold issue digits terminal held store)
 (list* read hold issue (append digits (cons terminal (append held (list store))))))
(local (defthmd ts-rad-replay-of-one-root-window
 (let* ((ready (ts-row-state-after (ts-row-state-after prior read) hold))
        (answered (ts-rad-completed issue digits terminal ready)))
  (equal (ts-row-replay (ts-rad-window-pins read hold issue digits terminal held store) prior)
       (ts-row-state-after (ts-row-replay held answered) store)))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-window-pins ts-rad-completed ts-head-logit-replay-of-appended-history ts-row-replay
      endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rad-each-complete-normalization-square-root-writes-the-reference-denominator
 (let ((rad (ts-rad-value read prior))
       (pins (ts-rad-window-pins read hold issue digits terminal held store)))
  (implies (and (ts-rad-window-p read hold issue digits terminal held store prior)
                (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
       (equal (ts-rad-value next (ts-row-replay pins prior))
              (acl2::tp-value :isqrt (list (list :immediate rad))))))
 :hints (("Goal" :use ((:instance ts-rad-first-two-clocks-carry-the-input-radicand-to-issue (p read) (q hold) (r issue))
       (:instance ts-rad-all-twenty-three-physical-digits-give-the-integer-square-root
          (q (car (append held (list store)))) (prior (ts-row-state-after (ts-row-state-after prior read) hold)))
       (:instance ts-rad-the-root-is-held-until-writeback (pins held) (next store)
            (prior (ts-rad-completed issue digits terminal (ts-row-state-after (ts-row-state-after prior read) hold))))
       (:instance ts-rad-writeback-replaces-the-denominator-with-the-answer (p store) (q next)
         (prior (ts-row-replay held (ts-rad-completed issue digits terminal (ts-row-state-after (ts-row-state-after prior read) hold))))))
    :in-theory (union-theories '(ts-rad-window-p ts-rad-replay-of-one-root-window ts-rad-reference-result-has-23-bits
                      ts-rad-input-fits-operand (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Connect the trained model's radicand to a positive, correctly sized result.
(local (defthmd ts-rad-sum-of-squares-fits-37-bits
 (implies (acl2::s14-integer-between ss 0 68719476736) (unsigned-byte-p 37 ss))
 :hints (("Goal" :in-theory (enable acl2::s14-integer-between unsigned-byte-p integer-range-p)))))
(local (defthmd ts-rad-rms-multiply-add
 (equal (acl2::s14-m1-op :mac 10737 ss 256) (+ 10737 (* 256 ss)))
 :hints (("Goal" :in-theory (enable acl2::s14-m1-op acl2::tp-value)))))
(local (defthmd ts-rad-rms-op-is-the-same-square-root
 (equal (acl2::s14-m1-op :isqrt rad 0 0) (acl2::tp-value :isqrt (list (list :immediate rad))))
 :hints (("Goal" :in-theory (e/d (acl2::s14-m1-op acl2::tp-value) (acl2::tp-root-iter integer-length))))))
(defthmd ts-rad-all-model-rms-inputs-select-the-checked-hardware-domain
 (implies (and (acl2::s14-a16-listp xs) (<= (len xs) 64))
   (let* ((ss (acl2::s14-rms-scan xs 0)) (rad (acl2::s14-m1-op :mac 10737 ss 256))
          (den (acl2::s14-m1-op :isqrt rad 0 0)))
      (and (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1)
           (posp den) (unsigned-byte-p 23 den))))
 :hints (("Goal" :use ((:instance acl2::s14-m1-rms-64-products-and-radicand-fit (acl2::xs xs))
      (:instance s14-rms-normalization-uses-a-positive-physical-divisor (xs xs))
      (:instance ts-rad-rms-input-is-always-odd (sum-of-squares (acl2::s14-rms-scan xs 0))))
   :in-theory (union-theories '(ts-rad-rms-multiply-add ts-rad-sum-of-squares-fits-37-bits acl2::loghead-identity)
                              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rad-the-fitted-square-root-supplies-the-positive-model-denominator
 (let* ((rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (pins (ts-rad-window-pins read hold issue digits terminal held store))
        (word (ts-rad-value next (ts-row-replay pins prior))))
  (implies (and (acl2::s14-a16-listp xs) (<= (len xs) 64)
        (ts-rad-window-p read hold issue digits terminal held store prior)
        (equal (ts-rad-value read prior) rad))
     (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word))))
 :hints (("Goal" :use (ts-rad-all-model-rms-inputs-select-the-checked-hardware-domain
               ts-rad-each-complete-normalization-square-root-writes-the-reference-denominator)
    :in-theory (union-theories '(ts-rad-rms-op-is-the-same-square-root) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
