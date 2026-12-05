; Trace both divider fault flags from projection entry through all clear and multiply-add clocks.
(in-package "SV")
(include-book "fitted-projection-scaling-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Check the two fault flag updates for qualified clear and multiply-add clocks.
(defun ts-fp-projection-flag-guard ()
 (m5d-vg-all (list (ts-gm-sites '(53 54 84 85)) (ts-head-clock-sized 7 (ts-launch-observe :age))
     (m5d-vg-test '=== (ts-launch-observe :busy) 1) (m5d-vg-test '=== (ts-launch-observe :fault) 0)
     (m5d-vg-test '=== (ts-control-cancel-form) 0) (m5d-vg-test '=== (ts-div-flag nil nil) 0)
                    (m5d-vg-test '=== (ts-div-flag t nil) 0))))
(defun ts-fp-checked (fault) (ts-qd-selected (ts-fp-projection-flag-guard) (ts-div-flag fault t)))
(ts-factor-compare (ts-fp-checked nil) (ts-sscan-zero) ts-fp-clear-and-mac-have-no-pending-zero-divisor)
(ts-factor-compare (ts-fp-checked t) (ts-sscan-zero) ts-fp-clear-and-mac-have-no-divider-fault)

(local (defthmd ts-fp-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-fp-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-fp-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-fp-known-equality ts-fp-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))


(local (defthmd ts-fp-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))


(local (defthmd ts-fp-qualified-flag-guard
 (implies (and (member-equal pc '(53 54 84 85)) (unsigned-byte-p 7 age) (ts-factor-clock-p pc age env) (ts-div-safe-flags-p env))
   (equal (svex-eval (ts-fp-projection-flag-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-fp-projection-flag-guard ts-div-safe-flags-p ts-factor-clock-p ts-fp-sites-equality
    ts-fp-known-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-fp-bitand ts-row-eval-of-integer
    endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e 4vec-bitand) (:e integer-listp) (:e integerp) (:e natp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-fp-both-next-flags-are-zero
 (implies (and (member-equal pc '(53 54 84 85)) (unsigned-byte-p 7 age) (ts-factor-clock-p pc age env) (ts-div-safe-flags-p env))
   (and (equal (svex-eval (ts-div-flag nil t) env) 0) (equal (svex-eval (ts-div-flag t t) env) 0)))
 :hints (("Goal" :use (ts-fp-qualified-flag-guard ts-fp-clear-and-mac-have-no-pending-zero-divisor ts-fp-clear-and-mac-have-no-divider-fault
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fp-projection-flag-guard)) (rhs (ts-div-flag nil t)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-fp-projection-flag-guard)) (rhs (ts-div-flag t t))))
   :in-theory (union-theories '(ts-fp-checked ts-qd-selected ts-sscan-zero ts-row-eval-of-integer (:e integerp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fp-a-clear-or-multiply-add-clock-preserves-zero-divider-flags-from-the-cursor-alone
 (implies (and (member-equal pc '(53 54 84 85)) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-div-safe-flags-p (ts-qn-env p prior)))
   (ts-div-safe-flags-p (ts-factor-rising-env p q prior)))
 :hints (("Goal" :use ((:instance ts-fp-both-next-flags-are-zero (env (ts-qn-env p prior)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil) (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
    :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-row-state-after ts-div-safe-flags-p
       car-cons cdr-cons (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-fp-old-register-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-fp-path (fault)
 (if fault '("core" . "div_fault") '("core" "divider" . "divide_by_zero_q")))
(defun ts-fp-old-flag (fault prior)
 (4vec-concat 1 (svex-env-lookup (s14-public-register-key (ts-fp-path fault)) prior) 0))
(defun ts-fp-safe-p (prior) (and (equal (ts-fp-old-flag nil prior) 0) (equal (ts-fp-old-flag t prior) 0)))
(local (defthmd ts-fp-read-flag-form
 (equal (svex-eval (ts-div-flag fault nil) env)
        (4vec-concat 1 (svex-eval (ts-add-reg (ts-fp-path fault) nil) env) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-div-flag ts-launch-word ts-fp-path ts-add-reg s14-public-limit-term
    ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-fp-flag-does-not-depend-on-the-next-pin
 (implies (booleanp fault)
  (equal (svex-eval (ts-div-flag fault nil) (ts-qn-env p prior)) (ts-fp-old-flag fault prior)))
 :hints (("Goal" :cases (fault) :use ((:instance ts-fp-old-register-lookup (path (ts-fp-path fault))))
    :in-theory (union-theories '(booleanp ts-fp-read-flag-form ts-fp-old-flag (:e ts-fp-path)
      (:e ts-head-weight-path-compatible-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-fp-the-safe-flag-predicate-reads-only-prior-registers
 (equal (ts-div-safe-flags-p (ts-qn-env p prior)) (ts-fp-safe-p prior))
 :hints (("Goal" :in-theory (union-theories '(ts-div-safe-flags-p ts-fp-safe-p ts-fp-flag-does-not-depend-on-the-next-pin
       (:e booleanp) (:e equal)) (theory 'minimal-theory)))))
(local (defthmd ts-fp-stored-flags-around-one-clock
 (implies (and (member-equal pc '(53 54 84 85)) (unsigned-byte-p 7 age) (ts-qn-bits-p p)
      (ts-factor-clock-p pc age (ts-qn-env p prior)) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-row-state-after prior p)))
 :hints (("Goal" :use ((:instance ts-fp-a-clear-or-multiply-add-clock-preserves-zero-divider-flags-from-the-cursor-alone (q nil)))
    :in-theory (union-theories '(ts-factor-rising-env ts-fp-the-safe-flag-predicate-reads-only-prior-registers)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-fp-count (n) (if (zp n) 0 (1+ (ts-fp-count (1- n))))))
(local (defthmd ts-fp-eight-clock-age
 (implies (and (posp n) (<= n 8)) (and (unsigned-byte-p 7 (1- n)) (natp (1- n)) (<= (1- n) 8)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(defthmd ts-fp-an-entire-clear-or-multiply-add-preserves-both-flags
 (implies (and (member-equal pc '(53 54 84 85)) (natp n) (<= n 8) (ts-wd-window-p n pc row pins prior) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-fp-count n) :in-theory (union-theories '((:induction ts-fp-count) ts-wd-window-p ts-mp-state-at natp zp)
     (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fp-eight-clock-age (:instance ts-fp-stored-flags-around-one-clock
      (age (1- n)) (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :expand ((ts-wd-window-p n pc row pins prior) (ts-mp-state-at n pins prior))
    :in-theory (union-theories '(ts-ow-clock-p ts-mp-env-at posp natp zp) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-mp-state-at natp zp (:e zp) (:e equal)) (theory 'minimal-theory)))))

(local (defun ts-fp-induct (n row chunks prior)
 (if (zp n) (list row chunks prior)
   (ts-fp-induct (1- n) (1+ row) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(local (defthmd ts-fp-clear-window-has-the-required-clock-controls
 (implies (ts-ps-window-p n pc row pins prior) (ts-wd-window-p n pc row pins prior))
 :hints (("Goal" :induct (ts-fp-count n) :in-theory (union-theories '((:induction ts-fp-count) ts-ps-window-p ts-wd-window-p zp)
       (theory 'minimal-theory))))))
(defthmd ts-fp-the-two-clear-sweeps-preserve-the-initial-fault-flags
 (implies (and (member-equal pc '(53 84)) (ts-ps-clear-rows-p n pc row chunks prior) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-sscan-finish n chunks prior)))
 :hints (("Goal" :induct (ts-fp-induct n row chunks prior)
   :in-theory (union-theories '((:induction ts-fp-induct) ts-ps-clear-rows-p ts-sscan-finish zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-fp-an-entire-clear-or-multiply-add-preserves-both-flags (n 8) (pins (car chunks)))
       (:instance ts-fp-clear-window-has-the-required-clock-controls (n 8) (pins (car chunks))))
    :expand ((:free (pc) (ts-ps-clear-rows-p n pc row chunks prior)) (ts-sscan-finish n chunks prior))
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal)
        (:e natp) (:e <) (:e equal) zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fp-mac-sites
 (implies (member-equal pc '(55 86)) (member-equal (ts-wd-mac pc) '(53 54 84 85)))
 :hints (("Goal" :in-theory (enable ts-wd-mac member-equal)))))
(defthmd ts-fp-every-column-of-a-trained-matrix-retains-the-safe-flags
 (implies (and (member-equal pc '(55 86)) (ts-src-windows-p n pc ell row column chunks prior) (ts-fp-safe-p prior))
   (ts-fp-safe-p (ts-src-after n chunks prior)))
 :hints (("Goal" :induct (ts-fp-induct n column chunks prior)
   :in-theory (union-theories '((:induction ts-fp-induct) ts-src-windows-p ts-src-after zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-fp-mac-sites (:instance ts-fp-an-entire-clear-or-multiply-add-preserves-both-flags
        (n 8) (pc (ts-wd-mac pc)) (pins (car chunks))))
    :expand ((:free (pc) (ts-src-windows-p n pc ell row column chunks prior)) (ts-src-after n chunks prior))
    :in-theory (union-theories '((:e natp) (:e <) (:e equal) zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-fp-counted-macs-end-in-the-same-physical-state
 (equal (ts-wd-after (acl2::s14-project-terms n column weights src ell row ram rom tape) chunks prior)
        (ts-src-after n chunks prior))
 :hints (("Goal" :induct (ts-fp-induct n column chunks prior)
    :in-theory (union-theories '((:induction ts-fp-induct) acl2::s14-project-terms ts-wd-after ts-src-after
        endp car-cons cdr-cons zp (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-fp-row-state-agrees-with-the-count
 (equal (ts-wv-row-after pc ell row ram tape chunks prior) (ts-src-after (ts-pr-columns pc) chunks prior))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-row-after ts-wd-trained-pairs ts-fp-counted-macs-end-in-the-same-physical-state)
       (theory 'minimal-theory))))))
(local (defthmd ts-fp-a-complete-row-retains-both-safe-flags
 (implies (and (member-equal pc '(55 86)) (ts-src-windows-p (ts-pr-columns pc) pc ell row 0 chunks prior) (ts-fp-safe-p prior))
    (ts-fp-safe-p (ts-wv-row-after pc ell row ram tape chunks prior)))
 :hints (("Goal" :use ((:instance ts-fp-every-column-of-a-trained-matrix-retains-the-safe-flags (n (ts-pr-columns pc)) (column 0)))
    :in-theory (union-theories '(ts-fp-row-state-agrees-with-the-count) (theory 'minimal-theory))))))
(defthmd ts-fp-all-sixty-four-trained-rows-preserve-the-zero-divider-flags
 (implies (and (member-equal pc '(55 86)) (ts-src-rows-p n row pc ell ram tape rows prior) (ts-fp-safe-p prior))
      (ts-fp-safe-p (ts-wv-after n row pc ell ram tape rows prior)))
 :hints (("Goal" :induct (ts-wv-after n row pc ell ram tape rows prior)
   :in-theory (union-theories '((:induction ts-wv-after) ts-src-rows-p ts-wv-after ts-fp-a-complete-row-retains-both-safe-flags zp)
      (theory 'minimal-theory)))))

(local (defthmd ts-fp-clear-site
 (implies (member-equal pc '(55 86)) (member-equal (ts-wv-clear-pc pc) '(53 84)))
 :hints (("Goal" :in-theory (enable ts-wv-clear-pc member-equal)))))
(defthmd ts-fp-initial-safe-flags-hold-at-the-first-scaling-division
 (let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-fp-safe-p prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows next)) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared))
    (ts-div-safe-flags-p (ts-qn-env next products))))
 :hints (("Goal" :use (ts-fp-clear-site
     (:instance ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry (chunks clears) (next (ts-ms-row-pin rows next)))
     (:instance ts-fp-the-two-clear-sweeps-preserve-the-initial-fault-flags (n 64) (row 0) (pc (ts-wv-clear-pc pc)) (chunks clears))
     (:instance ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock (prior (ts-sscan-finish 64 clears prior)))
     (:instance ts-fp-all-sixty-four-trained-rows-preserve-the-zero-divider-flags (n 64) (row 0) (prior (ts-sscan-finish 64 clears prior))))
   :in-theory (union-theories '(ts-fp-the-safe-flag-predicate-reads-only-prior-registers) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-fp-one-safe-projection-entry-executes-the-trained-output-block-and-reaches-the-residual
 (let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows (ts-sc-pin scales next))) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-fp-safe-p prior) (ts-sc-live-rows 64 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (ts-pc-aligned-p (+ 2 pc) 0 0 ell pos limit (ts-qn-env next after))
        (ts-iter-agrees-p nil (ts-qn-env next after)) (ts-div-safe-flags-p (ts-qn-env next after)))))
 :hints (("Goal" :use (ts-sc-the-two-fitted-projections-match-the-complete-trained-model-block-and-reach-the-residual
       (:instance ts-fp-initial-safe-flags-hold-at-the-first-scaling-division (next (ts-sc-pin scales next))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
