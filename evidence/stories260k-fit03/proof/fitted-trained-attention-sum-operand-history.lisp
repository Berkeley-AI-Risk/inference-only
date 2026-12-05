; Discharge the remaining saved operand bit for value accumulation from the preceding normalization result.
(in-package "SV")
(include-book "fitted-trained-attention-original-mac" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-ass-fetch-pcs* '(3 4 60 61 91 92))
(defun ts-ass-away () (m5d-vg-all (list (ts-head-clock-sized 8 (ts-launch-observe :pc)) (m5d-vg-test '=== (ts-gm-sites *ts-ass-fetch-pcs*) 0))))
(defun ts-ass-port (next) (ts-qd-selected (ts-ass-away) (ts-rms-ss t next)))
(ts-factor-compare (ts-ass-port t) (ts-ass-port nil) ts-ass-holds-outside-the-six-fetch-instructions)
(local (defthmd ts-ass-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-ass-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-ass-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-ass-known-equality ts-ass-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-ass-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-ass-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-ass-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-ass-away-p (pc) (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ass-fetch-pcs*))))
(local (defthmd ts-ass-away-enables
 (implies (ts-ass-away-p (svex-eval (ts-launch-observe :pc) env)) (equal (svex-eval (ts-ass-away) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-ass-away-p ts-ass-away ts-ass-sites-equality ts-ass-known-equality ts-ass-eval-bitand
   ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
     (:e integer-listp) (:e integerp) (:e natp) (:e car) (:e cdr) (:e endp) (:e consp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ass-every-clock-outside-a-sum-fetch-retains-the-original-four-valued-register
 (implies (and (ts-qn-bits-p p) (ts-ass-away-p (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
  (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :use ((:instance ts-ass-away-enables (env (ts-qn-env p prior)))
       (:instance ts-ass-holds-outside-the-six-fetch-instructions (env (ts-qn-env p prior)))
       (:instance ts-ass-follow-sum (q nil)))
  :in-theory (union-theories '(ts-ass-port ts-ass-select-true ts-factor-rising-env ts-ff-frame-the-sum-operand-reads-only-the-starting-register)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-ass-span-p (n pins prior)
 (if (zp n) t (let ((i (1- n)))
  (and (ts-qn-bits-p (nth i pins)) (ts-ass-away-p (svex-eval (ts-launch-observe :pc) (ts-mp-env-at i pins prior)))
       (ts-ass-span-p i pins prior)))))
(local (defun ts-ass-count (n) (if (zp n) 0 (1+ (ts-ass-count (1- n))))))
(defthmd ts-ass-the-registered-sum-is-unchanged-through-any-span-outside-its-six-fetch-instructions
 (implies (ts-ass-span-p n pins prior) (equal (ts-ff-frame-sum (ts-mp-state-at n pins prior)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :induct (ts-ass-count n) :in-theory (union-theories '((:induction ts-ass-count) ts-ass-span-p ts-mp-state-at zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use ((:instance ts-ass-every-clock-outside-a-sum-fetch-retains-the-original-four-valued-register
             (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
       :in-theory (union-theories '(ts-ass-span-p ts-mp-state-at ts-mp-env-at zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-ass-at-attention (n pins history prior)
 (ts-mp-state-at n pins (ts-mp-state-at 656 history prior)))
(defthmd ts-ass-the-attention-entry-still-holds-the-sum-of-the-original-activation-squares
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior)))
   (and (unsigned-byte-p 48 (ts-ff-frame-sum (ts-ass-at-attention n pins history prior)))
     (equal (ts-ff-frame-sum (ts-ass-at-attention n pins history prior)) (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior)))))
 :hints (("Goal" :use ((:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pins history))
     (:instance ts-ass-the-registered-sum-is-unchanged-through-any-span-outside-its-six-fetch-instructions (prior (ts-mp-state-at 656 history prior))))
    :in-theory (union-theories '(ts-ass-at-attention) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-ass-value-sum-fetch-hold-retain
 (implies (ts-ard-read-p :value-sum 51 head col inner r h prior)
    (equal (ts-ff-frame-sum (ts-adp-before-issue r h prior)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :use ((:instance ts-ass-every-clock-outside-a-sum-fetch-retains-the-original-four-valued-register (p r))
     (:instance ts-ass-every-clock-outside-a-sum-fetch-retains-the-original-four-valued-register (p h) (prior (ts-row-state-after prior r))))
   :in-theory (union-theories '(ts-adp-before-issue ts-ard-read-p ts-ard-clock-p ts-factor-clock-p ts-factor-rising-env ts-ass-away-p
       (:e unsigned-byte-p) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ass-the-residual-sum-bit-on-the-value-issue-clock-is-the-original-normalization-sum-bit
 (let* ((at (ts-ass-at-attention n pins history prior)) (env (ts-qn-env issue (ts-adp-before-issue r h at)))
        (bit (svex-eval (s14-public-limit-term 1 (ts-rms-ss t nil)) env)))
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior))
       (ts-ard-read-p :value-sum 51 head col inner r h at))
   (and (unsigned-byte-p 1 bit) (equal bit (loghead 1 (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior)))))))
 :hints (("Goal" :use (ts-ass-the-attention-entry-still-holds-the-sum-of-the-original-activation-squares
          (:instance ts-ass-value-sum-fetch-hold-retain (prior (ts-ass-at-attention n pins history prior))))
    :in-theory (union-theories '(ts-rng-width-on-an-integer ts-ff-frame-the-sum-operand-reads-only-the-starting-register
      bitops::unsigned-byte-p-of-loghead acl2::unsigned-byte-p-forward (:e natp) (:e <) (:e nfix) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defun ts-ass-value-window (head col inner ell trace at)
 (and (ts-adp-product-p t head col inner ell (nth 0 trace) (nth 1 trace) (nth 2 trace) at)
      (ts-ard-read-p :value-sum 51 head col inner (nth 0 trace) (nth 1 trace) at)
      (unsigned-byte-p 56 (ts-adp-original t t head col inner at))
      (ts-qn-bits-p (nth 3 trace)) (ts-factor-clock-p 51 3 (ts-mp-env-at 3 trace at))
      (ts-qn-bits-p (nth 4 trace)) (ts-factor-clock-p 51 4 (ts-mp-env-at 4 trace at))
      (ts-qn-bits-p (nth 5 trace)) (ts-factor-clock-p 51 5 (ts-mp-env-at 5 trace at))
      (ts-qn-bits-p (nth 6 trace)) (ts-factor-clock-p 51 6 (ts-mp-env-at 6 trace at))))
(local (defthmd ts-ass-well-defined-window
 (let ((at (ts-ass-at-attention n pins history prior)))
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior))
       (ts-ass-value-window head col inner ell trace at))
    (ts-asum-window-p t head col inner ell trace at)))
 :hints (("Goal" :use ((:instance ts-ass-the-residual-sum-bit-on-the-value-issue-clock-is-the-original-normalization-sum-bit
      (r (nth 0 trace)) (h (nth 1 trace)) (issue (nth 2 trace))))
   :in-theory (union-theories '(ts-ass-value-window ts-asum-window-p ts-adp-product-p ts-adp-read-p
      (:e booleanp) (:e ts-adp-site) (:e ts-krd-pc) (:e ts-adp-width) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ass-the-normalization-history-discharges-the-saved-bit-for-the-complete-value-dot-product
 (let ((at (ts-ass-at-attention n pins history prior)))
 (implies (and (ts-sumlatch-run-p pc ell pos limit history prior) (ts-ref-x-ram-agrees-p prior ram tape)
       (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))) (ts-ass-span-p n pins (ts-mp-state-at 656 history prior))
       (ts-ass-value-window head col inner ell trace at))
   (equal (svex-eval (ts-mp-mac nil) (ts-mp-env-at 7 trace at)) (ts-asum-value t head col inner ell at))))
 :hints (("Goal" :use (ts-ass-well-defined-window
        (:instance ts-asum-the-complete-attention-dot-product-step-at-store-uses-all-three-original-words
          (v t) (pins trace) (prior (ts-ass-at-attention n pins history prior))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
