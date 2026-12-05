; Carry the synchronous exponential lookup invariant through a complete request.
(in-package "SV")
(include-book "fitted-exponential-response"
  :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defthmd ts-exp-num-eval-equality
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-exp-num-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-exp-num-eval-select
 (equal (svex-eval (ts-slow-select a b c) env) (4vec-? (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (ts-slow-select svex-eval svexlist-eval svex-apply) (4vec-?))))))
(local (defthmd ts-exp-num-selected-one-or-zero
 (and (equal (4vec-? 1 a b) (4vec-fix a)) (equal (4vec-? 0 a b) (4vec-fix b)))
 :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))
(local (defthmd ts-exp-num-eval-less-than
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
    (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-exp-num-comparison-of-bounded-integers
 (implies (and (4vec-p val) (member-equal w '(1 31)))
 (iff (equal (4vec-bitand (4vec-bitnot (4vec-< val 0)) (4vec-< val (expt 2 w))) -1)
      (unsigned-byte-p w val)))
 :hints (("Goal" :cases ((integerp val)) :in-theory (union-theories '(4vec-< 4vec-p 4vec->upper 4vec->lower
     2vec->val 2vec-p bool->vec 4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand
     unsigned-byte-p integer-range-p member-equal) (current-theory 's14-public-unsigned-check)) :do-not-induct t))))
(defthmd ts-exp-num-symbolic-test-is-the-unsigned-type
 (implies (member-equal w '(1 31))
  (iff (equal (svex-eval (s14-public-unsigned-check w term) env) -1)
       (unsigned-byte-p w (svex-eval term env))))
 :hints (("Goal" :use ((:instance ts-exp-num-comparison-of-bounded-integers (val (svex-eval term env))))
     :in-theory (set-difference-theories (union-theories '(s14-public-unsigned-check svex-eval svexlist-eval svex-apply) (current-theory 's14-public-unsigned-check)) '(4vec-< 4vec-bitand 4vec-bitnot)) :do-not-induct t)))

(defun ts-exp-numeric-issue-p (env)
  (and (equal (svex-eval (ts-launch-observe :busy) env) 1)
       (equal (svex-eval (ts-launch-observe :fault) env) 0)
       (equal (svex-eval (car (ts-body-decoder)) env) 2)
       (equal (svex-eval (ts-launch-observe :age) env) 1)
       (equal (svex-eval (ts-control-cancel-form) env) 0)))

(defthmd ts-exp-numeric-issue-agrees-with-the-fitted-decoder
 (equal (svex-eval (ts-exp-issue) env) (if (ts-exp-numeric-issue-p env) 1 0))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-numeric-issue-p ts-exp-issue ts-exp-num-eval-equality ts-exp-num-bitand ts-exp-num-eval-select ts-exp-num-selected-one-or-zero ts-exp-num-eval-less-than m5d-vg-all ts-row-eval-of-integer (:e integerp) (:e 4vec-bitand)  endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                                (theory 'minimal-theory)) :do-not-induct t)))

(defun ts-exp-numeric-payload-p (next env)
 (let ((word (svex-eval (if next (ts-exp-next-payload 0) (ts-engine-lut-high-word 0)) env))
       (ep (svex-eval (ts-exp-field "endpoint_select_q" next) env)))
   (or (equal ep 1) (and (< 0 word) (<= word 1073741824)))))

(defthmd ts-exp-numeric-payload-agrees-with-the-fitted-comparison
 (let ((word (svex-eval (if next (ts-exp-next-payload 0) (ts-engine-lut-high-word 0)) env)))
   (implies (and (bitp (svex-eval (ts-exp-field "endpoint_select_q" next) env)) (integerp word))
      (equal (svex-eval (ts-exp-legal-payload next) env) (if (ts-exp-numeric-payload-p next env) 1 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-in-range ts-exp-legal-payload ts-exp-numeric-payload-p bitp (:e 4vec-fix) ts-exp-num-eval-equality ts-exp-num-bitand ts-exp-num-eval-select ts-exp-num-selected-one-or-zero ts-exp-num-eval-less-than m5d-vg-all ts-row-eval-of-integer (:e integerp) (:e 4vec-bitand)  endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                                (theory 'minimal-theory)) :do-not-induct t)))

(defun ts-exp-state-ready-p (next env)
 (let ((payload (svex-eval (if next (ts-exp-next-payload 0) (ts-engine-lut-high-word 0)) env))
       (valid (svex-eval (ts-exp-field "exp_valid" next) env))
       (endpoint (svex-eval (ts-exp-field "endpoint_select_q" next) env)))
   (and (bitp valid) (bitp endpoint) (unsigned-byte-p 31 payload)
        (equal (svex-eval (ts-exp-field "exp_range" next) env) 0)
        (implies (equal valid 1) (ts-exp-numeric-payload-p next env)))))

(defun ts-exp-inputs-ready-p (env)
 (let ((pc (svex-eval (ts-launch-observe :pc) env)))
   (and (unsigned-byte-p 8 pc) (< pc 99)
        (unsigned-byte-p 7 (svex-eval (ts-launch-observe :age) env))
        (equal (svex-eval (ts-launch-observe :busy) env) 1)
        (equal (svex-eval (ts-launch-observe :fault) env) 0)
        (equal (svex-eval (ts-control-cancel-form) env) 0)
        (implies (ts-exp-numeric-issue-p env)
                 (and (unsigned-byte-p 64 (svex-eval (ts-div-source :a) env))
                      (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) env)))))))

(defthmd ts-exp-physical-inputs-satisfy-the-lookup-guard
 (implies (and (ts-exp-state-ready-p nil env) (ts-exp-inputs-ready-p env))
          (equal (svex-eval (ts-exp-core-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-state-ready-p ts-exp-inputs-ready-p ts-exp-core-guard
        ts-exp-numeric-issue-agrees-with-the-fitted-decoder ts-exp-numeric-payload-agrees-with-the-fitted-comparison
        ts-product-clock-defined-operands-make-the-guard-true ts-product-clock-defined-operands-p
        bitp (:e 4vec-fix) (:e unsigned-byte-p) (:e natp) acl2::unsigned-byte-p-forward ts-exp-num-eval-equality ts-exp-num-bitand ts-exp-num-eval-select ts-exp-num-selected-one-or-zero ts-exp-num-eval-less-than m5d-vg-all ts-row-eval-of-integer (:e integerp) (:e 4vec-bitand)  endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
                                (theory 'minimal-theory)) :do-not-induct t)))

(defthmd ts-exp-actual-register-observes-the-preceding-write
  (implies (and (member-equal name '(("core" . "exp_valid") ("core" . "exp_range") ("core" . "endpoint_select_q") ("core" "exponential" "value_mem_value_mem_0_0_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_1_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_2_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_3_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_4_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_5_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_6_s" . "bp_reg_sync") ("core" "exponential" "value_mem_value_mem_0_7_s" . "bp_reg_sync")))
                (member-equal width '(1 3 4)) (bitp rst) (bitp rx))
     (equal (svex-eval (ts-launch-word width name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
            (svex-eval (ts-launch-word width name t) (ts-row-edge-env rst rx prior))))
  :hints (("Goal" :use (ts-row-state-form-denotes-actual-observed-clock)
           :in-theory (union-theories '(ts-launch-word s14-public-limit-term ts-row-eval-constant-width-concat ts-row-eval-of-integer
                        ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                        svex-env-lookup-of-append ts-row-state-after (:e ts-machine-tables) (:e s14-public-register-key)
                        (:e svex-env-boundp) mv-nth member-equal car-cons cdr-cons (:e natp) (:e integerp)
                        (:e member-equal) (:e mv-nth) (:e equal) (:e svar-p) (:e svar-fix) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-actual-edge-observes-the-lookup-flags
 (implies (and (member-equal name '("exp_valid" "exp_range" "endpoint_select_q")) (bitp rst) (bitp rx))
  (equal (svex-eval (ts-exp-field name nil) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (svex-eval (ts-exp-field name t) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-field member-equal ts-exp-actual-register-observes-the-preceding-write car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
          :do-not-induct t)))

(defthmd ts-exp-actual-edge-observes-the-packed-payload
 (implies (and (bitp rst) (bitp rx))
   (equal (svex-eval (ts-engine-lut-high-word 0) (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
          (svex-eval (ts-exp-next-payload 0) (ts-row-edge-env rst rx prior))))
 :hints (("Goal" :expand ((ts-engine-lut-high-word 0) (ts-exp-next-payload 0)
                          (ts-engine-lut-high-word 1) (ts-exp-next-payload 1)
                          (ts-engine-lut-high-word 2) (ts-exp-next-payload 2)
                          (ts-engine-lut-high-word 3) (ts-exp-next-payload 3)
                          (ts-engine-lut-high-word 4) (ts-exp-next-payload 4)
                          (ts-engine-lut-high-word 5) (ts-exp-next-payload 5)
                          (ts-engine-lut-high-word 6) (ts-exp-next-payload 6)
                          (ts-engine-lut-high-word 7) (ts-exp-next-payload 7))
          :in-theory (union-theories '(ts-engine-lut-bank ts-exp-actual-register-observes-the-preceding-write ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e integerp) (:e natp) (:e nfix) (:e str::natstr) (:e string-append) (:e string-append-lst) (:e eql) (:e <)  member-equal car-cons cdr-cons car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-ready-state-advances-one-lookup-clock
 (implies (and (ts-exp-state-ready-p nil env) (ts-exp-inputs-ready-p env))
  (and (ts-exp-state-ready-p t env)
       (equal (svex-eval (ts-exp-field "exp_valid" t) env)
              (if (ts-exp-numeric-issue-p env) 1 0))))
 :hints (("Goal" :use (ts-exp-physical-inputs-satisfy-the-lookup-guard
        ts-exp-issue-delivers-a-valid-bounded-response
        (:instance ts-exp-num-symbolic-test-is-the-unsigned-type
             (w 1) (term (ts-exp-field "endpoint_select_q" t)))
        (:instance ts-exp-num-symbolic-test-is-the-unsigned-type (w 31) (term (ts-exp-next-payload 0)))
        (:instance ts-exp-numeric-payload-agrees-with-the-fitted-comparison (next t)))
        :expand ((ts-exp-state-ready-p t env))
        :in-theory (union-theories '(ts-exp-numeric-issue-agrees-with-the-fitted-decoder
         ts-exp-num-eval-select ts-exp-num-selected-one-or-zero ts-row-eval-of-integer
         bitp (:e integerp) (:e 4vec-fix) (:e member-equal) (:e equal) acl2::unsigned-byte-p-forward
         unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-state-observation-agrees-across-the-edge
 (let ((now (ts-row-edge-env rst rx prior))
       (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
   (implies (and (bitp rst) (bitp rx))
     (equal (ts-exp-state-ready-p nil after) (ts-exp-state-ready-p t now))))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-state-ready-p ts-exp-numeric-payload-p
            ts-exp-actual-edge-observes-the-lookup-flags ts-exp-actual-edge-observes-the-packed-payload
            (:e member-equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))

(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun ts-exp-cursor-at-p (age s)
 (and (equal (nth 0 s) 1) (equal (nth 1 s) 0)
      (equal (car (s14-progress-decode (nth 2 s) (nth 8 s))) 2)
      (equal (nth 3 s) age)))
(fgl::def-fgl-thm ts-exp-model-retirement-follows-the-issue-clock
 (let* ((pc (loghead 8 pc)) (age (loghead 7 age)) (i (loghead 9 i)) (j (loghead 8 j))
        (k (loghead 3 k)) (ell (loghead 3 ell)) (pos (loghead 7 pos)) (limit (loghead 7 limit))
        (s (list 1 0 pc age i j k ell pos limit))
        (next (cadr (s14-progress-row s *m5d-vg-healthy-status*))))
    (implies (and (< pc 99) (s14-progress-domain s))
      (equal (ts-exp-cursor-at-p 2 (ts-iter-bounded-projection next)) (ts-exp-cursor-at-p 1 s))))
 :rule-classes nil)

(local (defthmd ts-exp-cursor-fields-as-list-selectors
 (and (equal (nth 0 s) (car s)) (equal (nth 1 s) (cadr s)) (equal (nth 2 s) (caddr s))
      (equal (nth 3 s) (cadddr s)) (equal (nth 8 s) (car (cddddr (cddddr s)))))
 :hints (("Goal" :in-theory (enable nth car cdr) :do-not-induct t))))

(local (defthmd ts-exp-bounded-projection-preserves-the-cursor
 (implies (s14-progress-domain s)
   (equal (ts-exp-cursor-at-p age (ts-iter-bounded-projection s)) (ts-exp-cursor-at-p age s)))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain ts-iter-bounded-projection ts-exp-cursor-at-p
    acl2::loghead-identity ts-exp-cursor-fields-as-list-selectors (:e loghead) (:e unsigned-byte-p) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-exp-cursor-response-is-due-one-clock-after-issue
 (implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
   (equal (ts-exp-cursor-at-p 2 (ts-body-next-coordinate s)) (ts-exp-cursor-at-p 1 s)))
 :hints (("Goal" :use (ts-body-reference-advances-the-program-and-budget ts-run-domain-preserved-by-the-program
           (:instance ts-run-source-domain-implies-the-physical-counter-widths (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
           (:instance ts-exp-model-retirement-follows-the-issue-clock (pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s)) (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))))
    :expand ((ts-body-canonical-active-p s) (ts-body-canonical-active-p (ts-body-next-coordinate s)))
    :in-theory (union-theories '(acl2::loghead-identity ts-exp-bounded-projection-preserves-the-cursor)
                          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-fitted-decoder-identifies-the-clock
 (equal (ts-exp-cursor-at-p age (ts-body-state env))
        (and (equal (svex-eval (ts-launch-observe :busy) env) 1)
             (equal (svex-eval (ts-launch-observe :fault) env) 0)
             (equal (ts-engine-op env) 2) (equal (svex-eval (ts-launch-observe :age) env) age)))
 :hints (("Goal" :use (ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-exp-cursor-at-p ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun ts-exp-source-ready-p (env)
 (implies (ts-exp-numeric-issue-p env)
     (and (unsigned-byte-p 64 (svex-eval (ts-div-source :a) env))
          (unsigned-byte-p 48 (svex-eval (ts-exp-ss-source) env)))))
(defthmd ts-exp-the-fitted-cursor-and-source-establish-the-input-types
 (implies (and (ts-engine-active-p env) (ts-exp-source-ready-p env)) (ts-exp-inputs-ready-p env))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-source-ready-p ts-exp-inputs-ready-p ts-engine-active-p
          ts-product-clock-defined-operands-p ts-body-cursor-order ts-body-cursor-forms endp (:e natp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp))
             (theory 'minimal-theory)) :do-not-induct t)))
(defun ts-exp-matches-p (env)
 (and (ts-exp-state-ready-p nil env)
      (equal (svex-eval (ts-exp-field "exp_valid" nil) env) (if (ts-exp-cursor-at-p 2 (ts-body-state env)) 1 0))))
(defthmd ts-exp-the-scheduled-invariant-supplies-the-consumed-response
 (implies (and (ts-engine-active-p env) (ts-exp-matches-p env) (ts-div-source-ready-p env))
          (ts-div-extra-contacts-p env))
 :hints (("Goal" :in-theory (union-theories '(ts-exp-matches-p ts-exp-fitted-decoder-identifies-the-clock
      ts-exp-state-ready-p ts-exp-numeric-payload-p ts-div-extra-contacts-p ts-engine-lut-ready-p
      ts-engine-core-bit ts-exp-field ts-engine-active-p car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-one-fitted-clock-keeps-the-lookup-on-schedule
 (let ((before (ts-row-edge-env rst rx prior)) (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-body-canonical-active-p (ts-body-state before))
                (< (nth 2 (ts-body-state before)) 99) (equal (svex-eval (ts-control-cancel-form) before) 0)
                (ts-exp-matches-p before) (ts-exp-source-ready-p before)
                (equal (ts-body-state after) (ts-body-next-coordinate (ts-body-state before))))
           (ts-exp-matches-p after)))
 :hints (("Goal" :use ((:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env rst rx prior)))
          (:instance ts-exp-the-fitted-cursor-and-source-establish-the-input-types (env (ts-row-edge-env rst rx prior)))
          (:instance ts-exp-ready-state-advances-one-lookup-clock (env (ts-row-edge-env rst rx prior)))
          ts-exp-state-observation-agrees-across-the-edge
          (:instance ts-exp-actual-edge-observes-the-lookup-flags (name "exp_valid"))
          (:instance ts-exp-cursor-response-is-due-one-clock-after-issue (s (ts-body-state (ts-row-edge-env rst rx prior))))
          (:instance ts-exp-fitted-decoder-identifies-the-clock (age 1) (env (ts-row-edge-env rst rx prior))))
    :in-theory (union-theories '(ts-exp-matches-p ts-engine-op ts-exp-numeric-issue-p (:e member-equal) (:e equal))
                    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-exp-contacts-p (pins prior)
 (if (endp pins) t
  (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
   (and (bitp (car p)) (bitp (cadr p)) (equal (svex-eval (ts-control-cancel-form) env) 0)
        (ts-exp-source-ready-p env) (ts-div-source-ready-p env)
        (ts-exp-contacts-p (cdr pins) (ts-row-state-after prior p))))))

(defun ts-exp-at-p (pins prior)
 (ts-exp-matches-p (ts-row-edge-env (caar pins) (cadar pins) prior)))

(local (defthmd ts-exp-nonempty-prefix-precedes-scoring
 (implies (and (consp pins) (ts-run-before-head-p s pins)) (< (nth 2 s) 99))
 :hints (("Goal" :expand ((ts-run-before-head-p s pins)) :in-theory (union-theories '(endp) (theory 'minimal-theory))
        :do-not-induct t))))

(defthmd ts-exp-one-body-clock-preserves-the-lookup-and-divider-invariants
 (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-iter-engines-match-p pins prior)
               (ts-div-flags-at-p pins prior) (ts-exp-at-p pins prior) (ts-exp-contacts-p pins prior))
    (let ((after (ts-row-state-after prior (car pins))))
     (and (ts-div-extra-contacts-p (ts-row-edge-env (caar pins) (cadar pins) prior))
          (equal (ts-body-current (cdr pins) after) (ts-body-next-coordinate s))
          (ts-body-canonical-active-p (ts-body-next-coordinate s))
          (ts-exp-at-p (cdr pins) after)
          (ts-div-flags-at-p (cdr pins) after)
          (ts-iter-engines-match-p (cdr pins) after))))
 :hints (("Goal" :use (ts-exp-nonempty-prefix-precedes-scoring ts-run-domain-preserved-by-the-program
      (:instance ts-exp-the-scheduled-invariant-supplies-the-consumed-response (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-div-the-source-contacts-imply-the-retirement-condition (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-run-a-model-coordinate-establishes-the-whole-fitted-cursor (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-iter-the-engine-invariants-discharge-both-ready-and-valid-checks (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-iter-the-reached-engine-state-supplies-the-digit-clock-hypotheses (root nil) (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-engine-active-pc-is-defined (env (ts-row-edge-env (caar pins) (cadar pins) prior)))
      (:instance ts-exp-one-fitted-clock-keeps-the-lookup-on-schedule (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-div-an-instruction-with-a-nonzero-source-preserves-both-fault-flags (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-body-fitted-clock-advances-the-program-and-decrements-the-budget (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root t) (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins)))
      (:instance ts-iter-one-uncancelled-clock-preserves-both-engine-schedules (root nil) (rst (caar pins)) (rx (cadar pins)) (next-rst (caadr pins)) (next-rx (cadadr pins))))
    :expand ((ts-exp-contacts-p pins prior) (:free (ss) (ts-run-before-head-p ss pins)))
    :in-theory (union-theories '(ts-body-current ts-exp-at-p ts-div-flags-at-p ts-iter-engines-match-p ts-head-clock-state-after-uses-the-two-pin-bits
                    (:e booleanp) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-the-issued-source-operands-suffice-through-the-pre-scoring-program
 (implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s) (ts-run-before-head-p s pins)
               (ts-iter-engines-match-p pins prior) (ts-div-flags-at-p pins prior) (ts-exp-at-p pins prior) (ts-exp-contacts-p pins prior))
    (ts-div-contacts-p pins prior))
 :hints (("Goal" :induct (ts-run-induct s pins prior)
    :in-theory (union-theories '((:induction ts-run-induct) ts-run-before-head-p ts-exp-contacts-p ts-div-contacts-p endp)
                        (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-exp-one-body-clock-preserves-the-lookup-and-divider-invariants)
     :do-not '(preprocess) :do-not-induct t)))

(defun ts-exp-initial-p (pins prior)
 (let ((env (ts-row-edge-env (caar pins) (cadar pins) prior)))
   (and (ts-exp-state-ready-p nil env) (equal (svex-eval (ts-exp-field "exp_valid" nil) env) 0))))
(defthmd ts-exp-idle-response-at-step-establishes-the-lookup-invariant
 (implies (and (equal (ts-body-current pins prior) (ts-run-initial cached limit)) (ts-exp-initial-p pins prior))
          (ts-exp-at-p pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-body-current ts-run-initial ts-exp-initial-p ts-exp-at-p ts-exp-matches-p
                  ts-exp-cursor-at-p nth car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))

(defun ts-exp-request-p (rst rx prior receiver regs transmitter cached prefix clears scan)
 (let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx)))
        (frame (ts-clearing-frame rst rx prior prefix)))
  (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
       (equal (+ 4096 (len prefix)) (ts-deadline-clocks cached limit)) (ts-iter-initial-engines-p prefix after)
       (ts-div-flags-at-p prefix after) (ts-exp-initial-p prefix after) (ts-exp-contacts-p prefix after)
       (equal (len clears) 4096) (ts-clearing-clock-pins-p clears frame)
       (equal (len scan) 262144) (ts-clearing-clock-pins-p scan (ts-row-replay clears frame)))))

(defthmd ts-exp-decoded-step-derives-the-lookup-response-at-use
 (implies (ts-exp-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
          (ts-div-request-p rst rx prior receiver regs transmitter cached prefix clears scan))
 :hints (("Goal" :use ((:instance ts-div-prefix-ends-before-scoring (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-run-decoded-step-establishes-the-model-coordinate (pins prefix))
       (:instance ts-iter-both-idle-engines-match-the-entry-from-the-decoded-step (pins prefix))
       (:instance ts-exp-idle-response-at-step-establishes-the-lookup-invariant (pins prefix) (prior (ts-row-state-after prior (list rst rx))) (limit (loghead 7 (1- (nth 5 regs)))))
       (:instance ts-exp-the-issued-source-operands-suffice-through-the-pre-scoring-program
         (pins prefix) (prior (ts-row-state-after prior (list rst rx))) (s (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))))))
    :in-theory (union-theories '(ts-exp-request-p ts-div-request-p ts-run-accepted-step-p ts-launch-agreement
                         bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))


(defthmd ts-exp-the-issued-operands-suffice-for-every-trained-score
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs)))) (store (ts-head-arithmetic-slot-env (+ (* 512 row) 511) scan start))
        (score (ts-head-logit-reference-row-score row pos ram tape)) (word (loghead 40 score)))
  (implies (and (ts-exp-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape)
                (unsigned-byte-p 9 row) (member-equal plane '(0 1)))
     (and (equal (svex-eval (ts-sampler-store-score-form) store) 1)
          (equal (logext 40 (svex-eval (ts-head-score-word-form "head_score" 40) store)) score)
          (equal (svex-eval (ts-row-port-enable-form plane t) store) 1)
          (equal (svex-eval (ts-row-port-base-form plane t) store) (* 32 row))
          (equal (svex-eval (ts-sampler-write-data-form plane) store)
                 (if (equal plane 0) (4vec-part-select 0 32 word) (4vec-part-select 32 8 word))))))
 :hints (("Goal" :use (ts-exp-decoded-step-derives-the-lookup-response-at-use
                        ts-div-the-five-operand-sites-suffice-for-every-trained-score)
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-exp-the-issued-operands-suffice-for-the-sampler-maximum
 (let* ((frame (ts-clearing-frame rst rx prior prefix)) (start (ts-row-replay clears frame))
        (pos (loghead 7 (1- (nth 5 regs))))
        (next (ts-row-edge-env next-rst next-rx (ts-head-arithmetic-slot-state 262144 scan start))))
  (implies (and (ts-exp-request-p rst rx prior receiver regs transmitter cached prefix clears scan)
                (ts-head-logit-frame-realizes-reference-normalization-p frame (ts-head-logit-reference-normalization pos ram tape) tape))
     (and (equal (svex-eval (ts-control-phase-form) next) 1)
          (unsigned-byte-p 40 (svex-eval (ts-score-path-best-form) next))
          (equal (logext 40 (svex-eval (ts-score-path-best-form) next))
                 (acl2::ts-maximum (ts-head-maximum-reference-score-vector pos ram tape))))))
 :hints (("Goal" :use (ts-exp-decoded-step-derives-the-lookup-response-at-use
                        ts-div-the-five-operand-sites-suffice-for-the-sampler-maximum)
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
