; Derive every arithmetic ready bit, both fault flags and a complete trained normalization row from uncancelled binary pins and the original positive divisor.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-physical-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-midlive-pcs* '(6 7 8 9 63 64 65 66))
(defun ts-midlive-sum-guard ()
 (m5d-vg-all (list (ts-gm-sites *ts-midlive-pcs*) (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-midlive-sum-port (next)
 (ts-qd-selected (ts-midlive-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-midlive-sum-port t) (ts-midlive-sum-port nil) ts-midlive-physical-sum-holds)
(local (defthmd ts-midlive-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-midlive-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-midlive-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-midlive-known-equality ts-midlive-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-midlive-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-midlive-sum-guard-on
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-midlive-pcs*)
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-midlive-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-midlive-sum-guard ts-midlive-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-midlive-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midlive-the-normalization-rows-preserve-the-sum-operand-latch
 (implies (and (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-midlive-pcs*)
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-midlive-physical-sum-holds ts-midlive-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-midlive-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-midlive-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-midlive-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-midlive-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(defun ts-midlive-model-conditions (base i row ell pos limit)
 (let* ((s (ts-midslot-coordinate base i row ell pos limit)) (pc (nth 2 s)) (age (nth 3 s)))
  (and (ts-body-canonical-active-p s) (< pc 99) (member-equal pc *ts-midlive-pcs*)
       (equal pc (+ base (ts-midslot-phase i))) (equal age (ts-midslot-age i))
       (equal (nth 0 s) 1) (equal (nth 1 s) 0)
       (not (equal (car (s14-progress-decode pc (nth 8 s))) 2))
       (implies (and (ts-div-source-case pc) (equal age 2))
           (and (equal i 18) (equal (ts-div-source-case pc) :den))))))
(local (fgl::def-fgl-thm ts-midlive-conditions-by-age
 (let ((i (loghead 8 i)) (b (if attention 6 63)) (row (loghead 6 row)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (and (< i 152) (ts-midclock-domain b row ell pos limit))
    (ts-midlive-model-conditions b i row ell pos limit))) :rule-classes nil))
(local (defthmd ts-midlive-conditions
 (implies (and (ts-midslot-valid-p i) (ts-midclock-domain base row ell pos limit)) (ts-midlive-model-conditions base i row ell pos limit))
 :hints (("Goal" :use ((:instance ts-midlive-conditions-by-age (attention (equal base 6))))
   :in-theory (union-theories '(ts-midslot-valid-p ts-midclock-domain member-equal acl2::loghead-identity car-cons cdr-cons
      (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(defthmd ts-midlive-the-two-engine-invariants-and-safe-flags-imply-every-ready-contact-in-a-normalization-row
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
          (ts-midslot-aligned-p base i row ell pos limit env) (equal (svex-eval (ts-control-cancel-form) env) 0)
          (ts-div-safe-flags-p env))
   (and (ts-engine-ready-p env) (ts-slow-input-ready-p nil env)
        (ts-factor-clock-p (+ base (ts-midslot-phase i)) (ts-midslot-age i) env)
        (member-equal (svex-eval (ts-launch-observe :pc) env) *ts-midlive-pcs*)
        (< (svex-eval (ts-launch-observe :pc) env) 99)))
 :hints (("Goal" :use (ts-midlive-conditions ts-midlive-cursor-fields ts-engine-op-is-the-program-opcode
     ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks
     (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil)))
   :in-theory (union-theories '(ts-midslot-aligned-p ts-midlive-model-conditions ts-factor-clock-p ts-iter-extra-contacts-p
       ts-div-safe-flags-p ts-div-flag ts-engine-core-bit (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-midlive-positive-den-p (env)
 (let ((d (svex-eval (ts-div-source :den) env))) (and (unsigned-byte-p 48 d) (< 0 d))))
(local (defthmd ts-midlive-source-ready
 (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
       (ts-midslot-aligned-p base i row ell pos limit env) (implies (equal i 18) (ts-midlive-positive-den-p env)))
   (ts-div-source-ready-p env))
 :hints (("Goal" :use (ts-midlive-conditions ts-midlive-cursor-fields)
    :in-theory (union-theories '(ts-midslot-aligned-p ts-midlive-model-conditions ts-div-source-ready-p ts-midlive-positive-den-p (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midlive-one-uncancelled-normalization-clock-preserves-the-flags-and-defined-sum-and-advances-both-engines
 (let ((env (ts-qn-env p prior)) (after (ts-row-state-after prior p)))
  (implies (and (ts-midclock-domain base row ell pos limit) (ts-midslot-valid-p i)
     (ts-midslot-aligned-p base i row ell pos limit env) (ts-ff-frame-aux-p prior) (ts-qn-bits-p p)
     (equal (svex-eval (ts-control-cancel-form) env) 0) (implies (equal i 18) (ts-midlive-positive-den-p env)))
    (and (ts-engine-ready-p env) (ts-ff-frame-aux-p after) (ts-midslot-aligned-p base (1+ i) row ell pos limit (ts-qn-env q after)))))
 :hints (("Goal" :use ((:instance ts-midlive-the-two-engine-invariants-and-safe-flags-imply-every-ready-contact-in-a-normalization-row (env (ts-qn-env p prior)))
    (:instance ts-midlive-source-ready (env (ts-qn-env p prior))) ts-midslot-a-qualified-clock-advances-the-whole-row-and-both-arithmetic-engines
    (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-midlive-the-normalization-rows-preserve-the-sum-operand-latch (env (ts-qn-env p prior)))
    (:instance ts-midlive-follow-sum)
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p q) (prior (ts-row-state-after prior p)))
    (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p q) (prior (ts-row-state-after prior p)))
    ts-fp-the-safe-flag-predicate-reads-only-prior-registers ts-ff-frame-the-sum-operand-reads-only-the-starting-register)
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-ff-frame-aux-p ts-head-clock-state-after-uses-the-two-pin-bits
      (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midlive-physical-den
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-den-state
 (equal (ts-rad-value p prior) (ts-ret-den-value prior))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-value ts-midlive-physical-den) (theory 'minimal-theory))))))
(local (defthmd ts-midlive-entry-den
 (equal (svex-eval (ts-mp-den t nil) (ts-mp-env-at 0 pins prior)) (ts-ret-den-value prior))
 :hints (("Goal" :use ((:instance ts-midlive-den-state (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-rad-value (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defun ts-midlive-entry-p (base row ell pos limit pins prior)
 (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-ff-frame-aux-p prior)
      (posp (ts-ret-den-value prior)) (unsigned-byte-p 48 (ts-ret-den-value prior))))
(local (defthmd ts-midlive-initial-eighteen-clocks-supply-the-positive-divisor
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-midseq-prefix-p 18 base pins prior))
   (ts-midlive-positive-den-p (ts-mp-env-at 18 pins prior)))
 :hints (("Goal" :use (ts-midlive-entry-den ts-midseq-the-physical-divide-issues-the-preceding-denominator-register
   (:instance ts-midseq-the-denominator-at-row-entry-is-retained-through-both-normalization-multiplications (n 16))
   (:instance ts-ff-frame-the-sum-operand-reads-only-the-starting-register (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-midlive-entry-p ts-ff-frame-aux-p ts-midseq-row-prefix-p ts-midlive-positive-den-p
      ts-midlive-entry-den ts-mp-env-at ts-midlive-den-state ts-rad-value posp (:e natp) (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-first-eighteen-ages
 (implies (and (ts-midclock-domain base row ell pos limit) (natp i) (< i 18))
    (and (equal (+ base (ts-midslot-phase i)) (ts-midseq-pc-at base i)) (equal (ts-midslot-age i) (ts-mp-age-at i))))
 :hints (("Goal" :in-theory (enable ts-midclock-domain ts-midseq-pc-at ts-midslot-phase ts-midslot-age ts-mp-age-at member-equal)))))
(defun ts-midlive-prefix (n base row ell pos limit pins prior)
 (let ((state (ts-mp-state-at n pins prior)))
  (and (ts-midslot-contacts-p n pins prior) (ts-ff-frame-aux-p state)
       (ts-midslot-aligned-p base n row ell pos limit (ts-mp-env-at n pins prior))
       (ts-midseq-prefix-p (min n 18) base pins prior))))
(local (defthmd ts-midlive-numeric-step
 (implies (and (natp i) (< i 152))
  (and (ts-midslot-valid-p i) (posp (1+ i)) (not (zp (1+ i))) (equal (1- (1+ i)) i)
    (implies (< i 18) (and (equal (min i 18) i) (equal (min (1+ i) 18) (1+ i))))
    (implies (<= 18 i) (and (equal (min i 18) 18) (equal (min (1+ i) 18) 18)))))
 :hints (("Goal" :in-theory (enable ts-midslot-valid-p unsigned-byte-p integer-range-p natp posp)))))
(local (defthmd ts-midlive-next-state
 (implies (natp i) (equal (ts-mp-state-at (1+ i) pins prior) (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-midlive-prefix-extend
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-midseq-pc-at base i) (ts-mp-age-at i) (ts-mp-env-at i pins prior))
       (ts-midseq-prefix-p i base pins prior)) (ts-midseq-prefix-p (1+ i) base pins prior))
 :hints (("Goal" :expand ((ts-midseq-prefix-p (1+ i) base pins prior))
   :in-theory (e/d (natp zp) (ts-midseq-prefix-p ts-factor-clock-p ts-midseq-pc-at ts-mp-age-at ts-qn-bits-p ts-mp-env-at nth))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-contacts-extend
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)
       (ts-engine-ready-p (ts-mp-env-at i pins prior)) (ts-midslot-contacts-p i pins prior)) (ts-midslot-contacts-p (1+ i) pins prior))
 :hints (("Goal" :expand ((ts-midslot-contacts-p (1+ i) pins prior))
   :in-theory (e/d (natp zp) (ts-midslot-contacts-p ts-engine-ready-p ts-control-cancel-form svex-eval ts-qn-bits-p ts-mp-env-at nth))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midlive-next
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (natp i) (< i 152)
      (ts-midlive-prefix i base row ell pos limit pins prior) (ts-qn-bits-p (nth i pins))
      (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))
   (ts-midlive-prefix (1+ i) base row ell pos limit pins prior))
 :hints (("Goal" :cases ((< i 18) (equal i 18))
   :use (ts-midlive-prefix-extend ts-midlive-contacts-extend ts-midlive-numeric-step ( :instance ts-midlive-first-eighteen-ages)
      ts-midlive-initial-eighteen-clocks-supply-the-positive-divisor
     (:instance ts-midlive-the-two-engine-invariants-and-safe-flags-imply-every-ready-contact-in-a-normalization-row (env (ts-mp-env-at i pins prior)))
     (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth i pins)) (prior (ts-mp-state-at i pins prior)))
     (:instance ts-midlive-one-uncancelled-normalization-clock-preserves-the-flags-and-defined-sum-and-advances-both-engines
         (p (nth i pins)) (q (nth (1+ i) pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-midlive-entry-p ts-midslot-entry-p ts-midlive-prefix ts-midlive-next-state ts-mp-env-at ts-ff-frame-aux-p
     min (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-midlive-count (n) (if (zp n) 0 (1+ (ts-midlive-count (1- n))))))
(local (defthmd ts-midlive-initial
 (implies (ts-midlive-entry-p base row ell pos limit pins prior) (ts-midlive-prefix 0 base row ell pos limit pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior) (ts-midseq-prefix-p 0 base pins prior) (ts-midslot-contacts-p 0 pins prior))
    :in-theory (union-theories '(ts-midlive-prefix ts-midlive-entry-p ts-midslot-entry-p min (:e <) (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-midlive-previous
 (implies (and (posp n) (<= n 152)) (and (natp (1- n)) (< (1- n) 152) (<= (1- n) 152) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable natp posp)))))
(defthmd ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule
 (implies (and (natp n) (<= n 152) (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p n pins prior))
   (ts-midlive-prefix n base row ell pos limit pins prior))
 :hints (("Goal" :induct (ts-midlive-count n) :in-theory (union-theories '((:induction ts-midlive-count) ts-nc-live-window-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midlive-previous (:instance ts-midlive-next (i (1- n))))
     :in-theory (union-theories '(ts-nc-live-window-p natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :use ts-midlive-initial)))
(defthmd ts-midlive-the-live-row-establishes-all-the-controls-and-retains-the-next-entry-registers
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p 152 pins prior))
  (and (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)
       (ts-ff-frame-aux-p (ts-mp-state-at 152 pins prior))
       (ts-midslot-aligned-p base 152 row ell pos limit (ts-mp-env-at 152 pins prior))))
 :hints (("Goal" :use ((:instance ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule (n 152))
      ts-midflat-one-controller-entry-supplies-the-control-and-address-hypotheses-of-the-trained-row)
   :in-theory (union-theories '(ts-midlive-prefix ts-midlive-entry-p ts-ff-frame-aux-p (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-midlive-a-single-live-row-starting-on-its-original-inputs-writes-the-trained-value-without-assuming-engine-contacts
 (let ((after (ts-mp-state-at 152 pins prior)))
 (implies (and (ts-midlive-entry-p base row ell pos limit pins prior) (ts-nc-live-window-p 152 pins prior)
      (ts-midkeep-inputs-p ram tape prior) (unsigned-byte-p 6 probe))
   (and (equal (ts-head-activation-column-word probe after)
          (if (equal probe row) (loghead 16 (ts-midframe-program-value base ell pos row ram tape)) (ts-head-activation-column-word probe prior)))
        (ts-midkeep-inputs-p ram tape after))))
 :hints (("Goal" :use ((:instance ts-midlive-uncancelled-pins-and-the-original-positive-divisor-determine-the-entire-row-schedule (n 152))
       ts-midflat-one-normalization-row-writes-the-reference-coordinate-on-the-same-152-clocks)
   :in-theory (union-theories '(ts-midlive-entry-p ts-midlive-prefix ts-ff-frame-aux-p (:e natp) (:e <) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
