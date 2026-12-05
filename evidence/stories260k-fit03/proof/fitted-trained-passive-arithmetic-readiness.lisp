; Preserve the controls required by the next request over an idle fitted edge.
(in-package "SV")
(include-book "fitted-trained-configured-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(local (defthmd ts-runidle-an-idle-engine-is-ready-for-the-digit-clock
 (implies (and (booleanp root) (ts-runidle-defined-idle-cursor-p env) (ts-iter-engine-idle-p root env))
   (ts-slow-input-ready-p root env))
 :hints (("Goal" :cases (root)
    :in-theory (union-theories '(ts-runidle-defined-idle-cursor-p ts-iter-engine-idle-p ts-slow-input-ready-p
         ts-slow-state ts-slow-width booleanp bitp unsigned-byte-p integer-range-p
         car-cons cdr-cons (:e car) (:e cdr) (:e expt) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-runidle-no-new-operation-is-issued-on-an-idle-clock
 (implies (and (booleanp root) (ts-runidle-defined-idle-cursor-p env) (ts-iter-engine-idle-p root env))
   (or (equal (ts-slow-service-next root env) '(0 0 0))
       (equal (ts-slow-service-next root env) (ts-slow-state root env))))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-defined-idle-cursor-p ts-iter-engine-idle-p
      ts-slow-service-next ts-slow-service-active-p acl2::m5d-slow-age-clock ts-slow-state
      car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-runidle-a-typed-idle-clock-keeps-an-engine-ready-for-the-next-launch
 (let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (booleanp root)
               (ts-runidle-defined-idle-cursor-p before) (ts-iter-engine-idle-p root before))
    (ts-iter-engine-idle-p root after)))
 :hints (("Goal" :use (
    (:instance ts-runidle-an-idle-engine-is-ready-for-the-digit-clock (env (ts-row-edge-env rst rx prior)))
    (:instance ts-runidle-no-new-operation-is-issued-on-an-idle-clock (env (ts-row-edge-env rst rx prior)))
    ts-slow-fitted-registers-take-one-independent-arithmetic-clock)
   :in-theory (union-theories '(ts-iter-engine-idle-p car-cons cdr-cons (:e unsigned-byte-p) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-runidle-typed-idle-guard ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 0)
     (m5d-vg-test '=== (ts-launch-observe :fault) 0)
     (ts-head-clock-sized 8 (ts-launch-observe :pc)) (ts-head-clock-sized 7 (ts-launch-observe :age))
     (ts-head-clock-sized 1 (ts-control-cancel-form))
     (m5d-vg-test '=== (ts-div-flag nil nil) 0) (m5d-vg-test '=== (ts-div-flag t nil) 0))))
(defun ts-runidle-idle-divider-flag (fault)
  (ts-qd-selected (ts-runidle-typed-idle-guard) (ts-div-flag fault t)))
(defun ts-runidle-clear-flag () 0)
(ts-factor-compare (ts-runidle-idle-divider-flag nil) (ts-runidle-clear-flag)
                   ts-runidle-an-idle-core-keeps-the-divide-by-zero-flag-clear)
(ts-factor-compare (ts-runidle-idle-divider-flag t) (ts-runidle-clear-flag)
                   ts-runidle-an-idle-core-keeps-the-divider-fault-flag-clear)

(local (defthmd ts-runidle-typed-idle-flags-satisfy-the-fitted-guard
 (implies (and (ts-runidle-defined-idle-cursor-p env) (ts-div-safe-flags-p env))
   (equal (svex-eval (ts-runidle-typed-idle-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-runidle-defined-idle-cursor-p ts-div-safe-flags-p
    ts-runidle-typed-idle-guard ts-product-clock-defined-size-makes-the-test-true
    ts-kpage-known-equality ts-kpage-eval-bitand m5d-vg-all endp car-cons cdr-cons ts-row-eval-of-integer
    (:e 4vec-bitand) (:e natp) (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-runidle-a-typed-idle-clock-preserves-both-safe-division-flags
 (let* ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (ts-runidle-defined-idle-cursor-p before) (ts-fp-safe-p prior))
    (ts-fp-safe-p out)))
 :hints (("Goal" :use (
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (list rst rx)))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
          (prior (ts-row-state-after prior (list rst rx))) (p nil))
    (:instance ts-runidle-typed-idle-flags-satisfy-the-fitted-guard (env (ts-row-edge-env rst rx prior)))
    (:instance ts-runidle-an-idle-core-keeps-the-divide-by-zero-flag-clear (env (ts-row-edge-env rst rx prior)))
    (:instance ts-runidle-an-idle-core-keeps-the-divider-fault-flag-clear (env (ts-row-edge-env rst rx prior)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t) (next-rst nil) (next-rx nil))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil) (next-rst nil) (next-rx nil)))
   :in-theory (union-theories '(ts-qn-env ts-runidle-idle-divider-flag ts-runidle-clear-flag
         ts-div-safe-flags-p ts-kpage-select-true ts-row-eval-of-integer car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e equal) (:e integerp))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-runidle-a-typed-idle-clock-carries-all-readiness-into-the-next-edge
 (let* ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (ts-runidle-defined-idle-cursor-p before)
          (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior)
          (ts-iter-initial-engines-p (list (list rst rx)) prior))
    (and (ts-fp-safe-p out) (ts-dual-lut-ready-p out) (ts-iter-initial-engines-p pins out))))
 :hints (("Goal" :use (
    ts-runidle-a-typed-idle-clock-preserves-both-safe-division-flags
    ts-runidle-a-cancelled-or-typed-idle-clock-prepares-the-lookup-pipeline
    (:instance ts-runidle-a-typed-idle-clock-keeps-an-engine-ready-for-the-next-launch
       (root t) (next-rst (caar pins)) (next-rx (cadar pins)))
    (:instance ts-runidle-a-typed-idle-clock-keeps-an-engine-ready-for-the-next-launch
       (root nil) (next-rst (caar pins)) (next-rx (cadar pins))))
   :in-theory (union-theories '(ts-iter-initial-engines-p
      car-cons cdr-cons (:e booleanp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
