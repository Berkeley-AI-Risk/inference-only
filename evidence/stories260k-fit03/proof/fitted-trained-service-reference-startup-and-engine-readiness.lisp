; Startup wire refinement and readiness at the reached vocabulary clock.
(in-package "SV")
(include-book "fitted-trained-service-vocabulary-and-wire-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-sampled-clock-the-controls-history-qualifies-its-next-two-pin-bits
 (implies (and (consp pins) (ts-sampled-clock-controls-agree-p pins prior model))
   (and (bitp (caar pins)) (bitp (cadar pins))))
 :hints (("Goal" :expand ((ts-sampled-clock-controls-agree-p pins prior model))
   :in-theory (union-theories '(ts-sampled-clock-current-controls-agree-p endp)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sampled-clock-configured-first-bit-and-reference-wire-follow-matched-controls
 (let* ((boot (ts-configured-first-rise powerup fall-first row))
        (start (mv-nth 0 boot))
        (first-bit (svex-env-lookup "uart_tx" (mv-nth 2 boot)))
        (reference (ts-sampled-clock-start)))
  (implies (and (acl2::s14-pu-row-p row)
                (ts-sampled-clock-controls-agree-p pins start reference))
    (equal (cons first-bit (ts-tx-observed-wire pins start))
           (cons 1 (ts-sampled-clock-wire pins reference)))))
 :hints (("Goal" :cases ((consp pins))
   :use (
     ts-fitted-configured-startup-initializes-observed-state
     (:instance ts-sampled-clock-the-controls-history-qualifies-its-next-two-pin-bits
        (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
        (model (ts-sampled-clock-start)))
     (:instance ts-tx-first-required-reset-contact
       (wanted *ts-reset-post-values*) (observed (mv-nth 2 (ts-configured-first-rise powerup fall-first row))))
     (:instance ts-service-configured-startup-establishes-idle-tape-and-serial-state)
     (:instance ts-sampled-clock-matched-controls-establish-the-entire-reference-serial-wire
        (prior (mv-nth 0 (ts-configured-first-rise powerup fall-first row)))
        (model (ts-sampled-clock-start))))
   :in-theory (union-theories '(ts-sampled-clock-start
       ts-tx-observed-wire ts-sampled-clock-wire endp nth car-cons cdr-cons
       (:e ts-sampled-clock-start) (:e acl2::tp-rx-reset) (:e zp) (:e binary-+)
       (:e car) (:e cdr) (:e endp) (:e equal) (:e consp))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampled-clock-request-deadline-matches-the-fitted-count
 (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))
    (equal (+ 265282 (ts-deadline-clocks cached limit))
           (ts-lpos-request-commit-clock cached limit)))
 :hints (("Goal" :use (ts-lpos-the-sampled-request-has-the-modeled-scoring-deadline)
    :in-theory (union-theories '(ts-lpos-request-commit-clock ts-lpos-request-before-scoring-clock
       fix-of-number acl2::commutativity-of-+ acl2::fold-consts-in-+
       acl2::associativity-of-+ (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-service-head-arithmetic-control-p (env)
 (and (equal (svex-eval (ts-launch-observe :busy) env) 1)
      (equal (svex-eval (ts-launch-observe :fault) env) 0)
      (equal (svex-eval (ts-launch-observe :pc) env) 99)
      (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
      (unsigned-byte-p 1 (svex-eval (ts-control-cancel-form) env))))

(local (defthmd ts-kpage-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))

(local (defthmd ts-service-head-an-idle-engine-is-ready-for-the-digit-clock
 (implies (and (booleanp root) (ts-service-head-arithmetic-control-p env) (ts-iter-engine-idle-p root env))
   (ts-slow-input-ready-p root env))
 :hints (("Goal" :cases (root)
    :in-theory (union-theories '(ts-service-head-arithmetic-control-p ts-iter-engine-idle-p ts-slow-input-ready-p
         ts-slow-state ts-slow-width booleanp bitp unsigned-byte-p integer-range-p
         car-cons cdr-cons (:e car) (:e cdr) (:e expt) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-service-head-slow-op-check (actual)
 (let* ((op (car (ts-body-decoder)))
        (slow (svex-call 'bitor (list (m5d-vg-test '=== op 9) (m5d-vg-test '=== op 11)))))
   (ts-qd-selected (m5d-vg-test '=== (ts-launch-observe :pc) 99) (if actual slow 0))))

(ts-factor-compare (ts-service-head-slow-op-check t) (ts-service-head-slow-op-check nil)
                   ts-service-head-never-issues-a-slow-op)

(local (defthmd ts-service-head-engine-op
 (implies (equal (svex-eval (ts-launch-observe :pc) env) 99)
   (not (member-equal (ts-engine-op env) '(9 11))))
 :hints (("Goal" :use (ts-service-head-never-issues-a-slow-op)
    :in-theory (union-theories '(ts-service-head-slow-op-check ts-kpage-known-equality
       ts-kpage-select-true ts-engine-op member-equal (:e member-equal)
       (:e 4vec-bitor) (:e 4vec-fix) (:e equal) ts-row-eval-of-integer
       svex-eval-of-svex-call svexlist-eval svex-apply 4veclist-fix 4veclist-nth-safe-of-cons
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e fnsym-fix) (:e zp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-head-a-vocabulary-clock-issues-no-iterative-operation
 (implies (and (booleanp root) (ts-service-head-arithmetic-control-p env) (ts-iter-engine-idle-p root env))
   (or (equal (ts-slow-service-next root env) '(0 0 0))
       (equal (ts-slow-service-next root env) (ts-slow-state root env))))
 :hints (("Goal" :use (ts-service-head-engine-op) :in-theory (union-theories '(ts-service-head-arithmetic-control-p ts-iter-engine-idle-p
      ts-slow-service-next ts-slow-service-active-p acl2::m5d-slow-age-clock ts-slow-state
      ts-service-head-engine-op member-equal (:e member-equal)
      car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-head-a-typed-vocabulary-clock-keeps-the-iterative-engine-ready
 (let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
 (implies (and (bitp rst) (bitp rx) (booleanp root)
               (ts-service-head-arithmetic-control-p before) (ts-iter-engine-idle-p root before))
    (ts-iter-engine-idle-p root after)))
 :hints (("Goal" :use (
    (:instance ts-service-head-an-idle-engine-is-ready-for-the-digit-clock (env (ts-row-edge-env rst rx prior)))
    (:instance ts-service-head-a-vocabulary-clock-issues-no-iterative-operation (env (ts-row-edge-env rst rx prior)))
    ts-slow-fitted-registers-take-one-independent-arithmetic-clock)
   :in-theory (union-theories '(ts-iter-engine-idle-p car-cons cdr-cons (:e unsigned-byte-p) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-head-typed-idle-guard ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1)
     (m5d-vg-test '=== (ts-launch-observe :fault) 0)
     (m5d-vg-test '=== (ts-launch-observe :pc) 99) (ts-head-clock-sized 7 (ts-launch-observe :age))
     (ts-head-clock-sized 1 (ts-control-cancel-form))
     (m5d-vg-test '=== (ts-div-flag nil nil) 0) (m5d-vg-test '=== (ts-div-flag t nil) 0))))
(defun ts-service-head-idle-divider-flag (fault)
  (ts-qd-selected (ts-service-head-typed-idle-guard) (ts-div-flag fault t)))
(defun ts-service-head-clear-flag () 0)
(ts-factor-compare (ts-service-head-idle-divider-flag nil) (ts-service-head-clear-flag)
                   ts-service-head-an-idle-core-keeps-the-divide-by-zero-flag-clear)
(ts-factor-compare (ts-service-head-idle-divider-flag t) (ts-service-head-clear-flag)
                   ts-service-head-an-idle-core-keeps-the-divider-fault-flag-clear)

(local (defthmd ts-service-head-typed-idle-flags-satisfy-the-fitted-guard
 (implies (and (ts-service-head-arithmetic-control-p env) (ts-div-safe-flags-p env))
   (equal (svex-eval (ts-service-head-typed-idle-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-service-head-arithmetic-control-p ts-div-safe-flags-p
    ts-service-head-typed-idle-guard ts-product-clock-defined-size-makes-the-test-true
    ts-kpage-known-equality ts-kpage-eval-bitand m5d-vg-all endp car-cons cdr-cons ts-row-eval-of-integer
    (:e 4vec-bitand) (:e natp) (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-head-a-vocabulary-clock-preserves-both-safe-division-flags
 (let* ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx) (ts-service-head-arithmetic-control-p before) (ts-fp-safe-p prior))
    (ts-fp-safe-p out)))
 :hints (("Goal" :use (
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (list rst rx)))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers
          (prior (ts-row-state-after prior (list rst rx))) (p nil))
    (:instance ts-service-head-typed-idle-flags-satisfy-the-fitted-guard (env (ts-row-edge-env rst rx prior)))
    (:instance ts-service-head-an-idle-core-keeps-the-divide-by-zero-flag-clear (env (ts-row-edge-env rst rx prior)))
    (:instance ts-service-head-an-idle-core-keeps-the-divider-fault-flag-clear (env (ts-row-edge-env rst rx prior)))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault t) (next-rst nil) (next-rx nil))
    (:instance ts-div-the-two-observed-flags-follow-the-real-edge (fault nil) (next-rst nil) (next-rx nil)))
   :in-theory (union-theories '(ts-qn-env ts-service-head-idle-divider-flag ts-service-head-clear-flag
         ts-div-safe-flags-p ts-kpage-select-true ts-row-eval-of-integer car-cons cdr-cons
         (:e car) (:e cdr) (:e consp) (:e equal) (:e integerp))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defun ts-service-head-cursor-checked-lookup-guard ()
  (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1)
     (m5d-vg-test '=== (ts-launch-observe :fault) 0)
     (m5d-vg-test '=== (ts-launch-observe :pc) 99)
     (ts-head-clock-sized 7 (ts-launch-observe :age))
     (ts-head-clock-sized 1 (ts-control-cancel-form))
     (m5d-vg-test '=== (ts-exp-field "exp_valid" nil) 0)
     (m5d-vg-test '=== (ts-exp-field "exp_range" nil) 0)
     (ts-head-clock-sized 1 (ts-exp-field "endpoint_select_q" nil))
     (ts-head-clock-sized 31 (ts-engine-lut-high-word 0)))))
(defun ts-service-head-cursor-checked-lut (field actual)
 (ts-qd-selected (ts-service-head-cursor-checked-lookup-guard)
   (if actual (ts-dual-lut-result field) (if (member-equal field '(:valid :range)) 0 -1))))
(ts-factor-compare (ts-service-head-cursor-checked-lut :valid t) (ts-service-head-cursor-checked-lut :valid nil)
                   ts-service-head-a-vocabulary-clock-keeps-exponential-valid-low)
(ts-factor-compare (ts-service-head-cursor-checked-lut :range t) (ts-service-head-cursor-checked-lut :range nil)
                   ts-service-head-a-vocabulary-clock-keeps-exponential-range-low)
(ts-factor-compare (ts-service-head-cursor-checked-lut :endpoint t) (ts-service-head-cursor-checked-lut :endpoint nil)
                   ts-service-head-a-vocabulary-clock-keeps-exponential-endpoint-defined)
(ts-factor-compare (ts-service-head-cursor-checked-lut :payload t) (ts-service-head-cursor-checked-lut :payload nil)
                   ts-service-head-a-vocabulary-clock-keeps-exponential-payload-defined)

(local (defthmd ts-service-head-cold-assignment-is-integer-for-a-fitted-key
 (implies (and (svar-p key) (member-equal key keys))
   (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
 :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
   :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p 4vec-p-when-integerp)))))

(defun ts-service-head-lut-data-path (bank)
 (list* "core" "exponential"
       (concatenate 'string "value_mem_value_mem_0_" (str::natstr bank) "_s") "bp_reg_sync"))
(defun ts-service-head-configured-path-p (path)
 (and (ts-head-weight-path-compatible-p path)
      (member-equal (s14-public-register-key path) (svex-alist-keys (car (ts-machine-tables))))))

(local (defthmd ts-service-head-idle-types-satisfy-the-hardware-guard
 (implies (and (ts-service-head-arithmetic-control-p env) (ts-dual-lut-idle env))
   (equal (svex-eval (ts-service-head-cursor-checked-lookup-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-service-head-arithmetic-control-p ts-dual-lut-idle
    ts-service-head-cursor-checked-lookup-guard ts-product-clock-defined-size-makes-the-test-true
    ts-kpage-known-equality ts-kpage-eval-bitand m5d-vg-all endp car-cons cdr-cons ts-row-eval-of-integer
    (:e 4vec-bitand) (:e natp) (:e car) (:e cdr) (:e consp) (:e endp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-service-head-a-vocabulary-clock-preserves-the-next-lookup-fields
 (implies (and (ts-dual-lut-idle env) (ts-service-head-arithmetic-control-p env))
   (and (equal (svex-eval (ts-exp-field "exp_valid" t) env) 0)
        (equal (svex-eval (ts-exp-field "exp_range" t) env) 0)
        (unsigned-byte-p 1 (svex-eval (ts-exp-field "endpoint_select_q" t) env))
        (unsigned-byte-p 31 (svex-eval (ts-exp-next-payload 0) env))))
 :hints (("Goal" :use (
     (:instance ts-exp-num-symbolic-test-is-the-unsigned-type (w 1) (term (ts-exp-field "endpoint_select_q" t)))
     (:instance ts-exp-num-symbolic-test-is-the-unsigned-type (w 31) (term (ts-exp-next-payload 0)))
     ts-service-head-a-vocabulary-clock-keeps-exponential-valid-low ts-service-head-a-vocabulary-clock-keeps-exponential-range-low
     ts-service-head-a-vocabulary-clock-keeps-exponential-endpoint-defined ts-service-head-a-vocabulary-clock-keeps-exponential-payload-defined
     ts-service-head-idle-types-satisfy-the-hardware-guard)
  :in-theory (union-theories '(ts-service-head-cursor-checked-lut
     ts-dual-lut-result ts-kpage-select-true ts-head-clock-sized ts-head-clock-eval-constant-test
     ts-row-eval-of-integer member-equal car-cons cdr-cons endp (:e endp) (:e integerp) (:e consp)
     (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))


(defthmd ts-service-head-a-vocabulary-clock-keeps-the-exponential-pipeline-ready
 (let ((before (ts-row-edge-env rst rx prior)) (out (ts-row-state-after prior (list rst rx))))
 (implies (and (bitp rst) (bitp rx)
           (ts-dual-lut-ready-p prior) (ts-service-head-arithmetic-control-p before))
  (ts-dual-lut-ready-p out)))
 :hints (("Goal" :use (
    (:instance ts-service-head-a-vocabulary-clock-preserves-the-next-lookup-fields (env (ts-row-edge-env rst rx prior)))
    (:instance ts-dual-lut-its-idle-condition-reads-only-registered-state (p (list rst rx)))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_valid") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_range") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "endpoint_select_q") (next-rst nil) (next-rx nil))
    (:instance ts-exp-actual-edge-observes-the-packed-payload (next-rst nil) (next-rx nil)))
   :in-theory (union-theories '(ts-dual-lut-ready-p ts-dual-lut-idle ts-qn-env
     bitp member-equal endp car-cons cdr-cons (:e endp) (:e car) (:e cdr) (:e consp) (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))


(defun ts-service-head-mac-flags-match (actual)
 (let ((enable (m5d-vg-test '=== (ts-head-clock-control-word) 355)))
   (ts-qd-selected enable
     (if actual
         (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1)
                           (m5d-vg-test '=== (ts-launch-observe :fault) 0)
                           (m5d-vg-test '=== (ts-launch-observe :pc) 99)
                           (m5d-vg-test '=== (ts-control-cancel-form) 0)))
       1))))

(ts-factor-compare (ts-service-head-mac-flags-match t) (ts-service-head-mac-flags-match nil)
                   ts-service-head-mac-packs-the-checked-engine-flags)

(defthmd ts-service-a-live-vocabulary-edge-has-the-ordinary-engine-controls
 (implies (ts-head-clock-live-mac-p env)
   (ts-service-head-arithmetic-control-p env))
 :hints (("Goal" :use (ts-service-head-mac-packs-the-checked-engine-flags)
   :in-theory (union-theories '(ts-service-head-mac-flags-match ts-head-clock-live-mac-p ts-service-head-arithmetic-control-p
        ts-kpage-known-equality ts-kpage-eval-bitand ts-kpage-select-true m5d-vg-all
        ts-launch-observe ts-head-clock-field unsigned-byte-p integer-range-p
        endp car-cons cdr-cons (:e 4vec-bitand) (:e endp) (:e car) (:e cdr) (:e consp) (:e integerp)
        (:e expt) (:e <) (:e equal) ts-row-eval-of-integer)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-a-live-vocabulary-clock-preserves-all-running-readiness
 (let* ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-state-after prior (list rst rx))))
  (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                (ts-fp-safe-p prior) (ts-dual-lut-ready-p prior)
                (ts-iter-initial-engines-p (list (list rst rx)) prior))
    (and (ts-fp-safe-p after) (ts-dual-lut-ready-p after) (ts-iter-initial-engines-p pins after))))
 :hints (("Goal" :use (
    (:instance ts-service-a-live-vocabulary-edge-has-the-ordinary-engine-controls
       (env (ts-row-edge-env rst rx prior)))
    ts-service-head-a-vocabulary-clock-preserves-both-safe-division-flags
    ts-service-head-a-vocabulary-clock-keeps-the-exponential-pipeline-ready
    (:instance ts-service-head-a-typed-vocabulary-clock-keeps-the-iterative-engine-ready
       (root t) (next-rst (caar pins)) (next-rx (cadar pins)))
    (:instance ts-service-head-a-typed-vocabulary-clock-keeps-the-iterative-engine-ready
       (root nil) (next-rst (caar pins)) (next-rx (cadar pins))))
   :in-theory (union-theories '(ts-iter-initial-engines-p car-cons cdr-cons (:e booleanp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-service-draw-clock-has-the-indexed-pin-values
 (implies (and (natp i) (ts-nc-live-window-p (1+ i) pins prior))
   (and (bitp (car (nth i pins))) (bitp (cadr (nth i pins)))
        (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0)))
 :hints (("Goal" :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (e/d (ts-qn-bits-p natp) (ts-mp-env-at ts-nc-live-window-p svex-eval nth ts-control-cancel-form))))))

(local (defthmd ts-service-two-draw-state-advances-are-indexed
 (implies (natp k)
   (equal (ts-row-state-after (ts-mp-state-at k pins prior) (list (car (nth k pins)) (cadr (nth k pins))))
          (ts-mp-state-at (1+ k) pins prior)))
 :hints (("Goal" :use (
     (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n k))
     (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth k pins)) (prior (ts-mp-state-at k pins prior))))
   :in-theory (union-theories '(ts-last-indexed-slot-state-is-the-original-clock-state acl2::commutativity-of-+
        (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-service-the-two-elapsed-draw-clocks-are-live-and-their-states-are-indexed
 (let* ((p (nth 268288 pins)) (q (nth 268289 pins))
        (begin (ts-mp-state-at 268288 pins prior))
        (rotate (ts-row-state-after begin (list (car p) (cadr p)))))
  (implies (ts-nc-live-window-p 268290 pins prior)
   (and (bitp (car p)) (bitp (cadr p)) (bitp (car q)) (bitp (cadr q))
        (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env (car p) (cadr p) begin)) 0)
        (equal (svex-eval (ts-control-cancel-form) (ts-row-edge-env (car q) (cadr q) rotate)) 0)
        (equal rotate (ts-mp-state-at 268289 pins prior))
        (equal (ts-row-state-after rotate (list (car q) (cadr q)))
               (ts-mp-state-at 268290 pins prior)))))
 :hints (("Goal" :use (
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 268290) (i 268289))
     (:instance ts-service-draw-clock-has-the-indexed-pin-values (i 268288))
     (:instance ts-service-draw-clock-has-the-indexed-pin-values (i 268289))
     (:instance ts-service-two-draw-state-advances-are-indexed (k 268288))
     (:instance ts-service-two-draw-state-advances-are-indexed (k 268289)))
   :in-theory (union-theories '(ts-mp-env-at ts-qn-env (:e natp) (:e equal) (:e <) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-service-product-start-numerics-come-from-the-two-elapsed-draw-clocks
 (let* ((draw (ts-mp-env-at 268288 pins prior))
        (product (ts-mp-state-at 268290 pins prior))
        (total (svex-eval (ts-mass-scan-total-form) draw))
        (word (acl2::ts-draw (ts-last-observed-words pins prior))))
  (implies (and (ts-nc-live-window-p 268290 pins prior) (ts-last-ready-p pins prior)
                (equal (svex-eval (ts-control-phase-form) draw) 5)
                (equal (svex-eval (ts-control-core-busy-form) draw) 0)
                (unsigned-byte-p 40 total)
                (not (equal (len history) 0))
                (ts-head-clock-uncanceled-window-p history product 0))
   (ts-product-clock-ready-p 0 total word 0 (ts-row-edge-env (caar history) (cadar history) product))))
 :hints (("Goal" :use (
     ts-service-the-two-elapsed-draw-clocks-are-live-and-their-states-are-indexed
     (:instance ts-service-two-live-draw-clocks-initialize-any-nonempty-live-product-prefix
        (rst (car (nth 268288 pins))) (rx (cadr (nth 268288 pins)))
        (rotate-rst (car (nth 268289 pins))) (rotate-rx (cadr (nth 268289 pins)))
        (product-pins history) (prior (ts-mp-state-at 268288 pins prior))))
   :in-theory (union-theories '(ts-last-ready-p ts-last-observed-words ts-mp-env-at ts-qn-env ts-cdf-draw-history-reaches-the-product
        ts-control-live-phase-p car-cons cdr-cons (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
