; Arithmetic issue and retirement contacts for the fitted sampled instruction schedule.
(in-package "SV")
(include-book "fitted-body-cursor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; The eight pROM output registers hold seven nibbles and three high bits.
(defun ts-engine-core-bit (name) (ts-launch-word 1 (cons "core" name) nil))
(defun ts-engine-lut-bank (bank width)
  (ts-launch-word width (list* "core" "exponential"
                (concatenate 'string "value_mem_value_mem_0_" (str::natstr bank) "_s")
                "bp_reg_sync") nil))
(defun ts-engine-lut-high-word (bank)
  (declare (xargs :measure (nfix (- 7 (nfix bank)))))
  (if (or (not (natp bank)) (>= bank 7)) (ts-engine-lut-bank 7 3)
      (svex-call 'concat (list 4 (ts-engine-lut-bank bank 4) (ts-engine-lut-high-word (1+ bank))))))
(defun ts-engine-healthy-form ()
  (b* ((age (ts-launch-observe :age)) (op (car (ts-body-decoder)))
       (issue (m5d-vg-test '=== age 2)) (retire (m5d-vg-test '=== age 127))
       (divide (m5d-vg-test '=== op 9)) (root (m5d-vg-test '=== op 11)) (lut (m5d-vg-test '=== op 2))
       (exp-data (ts-engine-lut-high-word 0))
       (exp-legal (svex-call '? (list (ts-engine-core-bit "endpoint_select_q") 1
          (m5d-vg-all (list (m5d-vg-test '< 0 exp-data) (m5d-vg-test '< exp-data 1073741825)))))))
   (m5d-vg-all (list
     (m5d-vg-imp (m5d-vg-all (list divide issue))
        (m5d-vg-all (list (m5d-vg-test '=== (ts-engine-core-bit "busy_q") 0)
                          (m5d-vg-test '=== (ts-engine-core-bit "div_valid") 0))))
     (m5d-vg-imp (m5d-vg-all (list root issue))
        (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-word 1 '("core" "root" . "busy_q") nil) 0)
                          (m5d-vg-test '=== (ts-engine-core-bit "root_valid") 0))))
     (m5d-vg-imp (m5d-vg-all (list divide retire))
        (m5d-vg-all (list (m5d-vg-test '=== (ts-engine-core-bit "div_valid") 1)
                          (m5d-vg-test '=== (ts-engine-core-bit "div_fault") 0))))
     (m5d-vg-imp (m5d-vg-all (list root retire)) (m5d-vg-test '=== (ts-engine-core-bit "root_valid") 1))
     (m5d-vg-imp (m5d-vg-all (list lut issue))
        (m5d-vg-all (list (ts-engine-core-bit "exp_valid") (m5d-vg-test '=== (ts-engine-core-bit "exp_range") 0) exp-legal)))))))
(defun ts-engine-lut-issue-form ()
 (ts-settings-binary-and (list (svex-call '=== (list (car (ts-body-decoder)) 2))
                              (svex-call '=== (list (ts-launch-observe :age) 2)))))
(defun ts-engine-lut-defined-guard (term)
 (svex-call '?* (list (ts-engine-lut-issue-form)
     (ts-product-clock-guarded '(31 1) (list (ts-engine-lut-high-word 0) (ts-engine-core-bit "endpoint_select_q")) term)
     term)))
(defun ts-engine-live-clock (term)
  (ts-product-clock-guarded '(8 7) (list (ts-launch-observe :pc) (ts-launch-observe :age))
     (svex-call '?* (list (ts-settings-binary-and
         (list (svex-call '=== (list (ts-control-cancel-form) 0))
               (svex-call '=== (list (ts-launch-observe :busy) 1))
               (svex-call '< (list (ts-launch-observe :pc) 99))
               (svex-call '=== (list (ts-launch-observe :fault) 0))
               (svex-call '=== (list (ts-engine-healthy-form) 1))))
                 (ts-engine-lut-defined-guard term) 0))))
(make-event
 (b* ((lhs (ts-engine-live-clock (ts-launch-output :fault)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) nil)))
  (value `(defthmd ts-engine-healthy-contacts-preclude-a-new-fault
   (equal (svex-eval (ts-engine-live-clock (ts-launch-output :fault)) env) 0)
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
        (lhs (ts-engine-live-clock (ts-launch-output :fault))) (rhs 0) (masks nil) (proof ',pf)))
     :in-theory (union-theories '((:e ts-engine-live-clock) (:e ts-launch-output) (:e s14-public-bit-difference)
          (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment
          ts-row-eval-of-integer (:e integerp) (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))))

; State the divide, square-root and exponential obligations in numerical terms.

(local
 (defthmd ts-engine-eval-test
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
       svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd ts-engine-eval-imp
   (implies (bitp (svex-eval a env))
     (equal (svex-eval (m5d-vg-imp a b) env)
            (if (equal (svex-eval a env) 1) (svex-eval b env) 1)))
   :hints (("Goal" :in-theory (enable m5d-vg-imp svex-eval svexlist-eval
                           svex-apply 4vec-? 3vec-? bitp)))))

(local
 (defun ts-engine-all-values (terms env)
   (if (endp terms) 1
     (4vec-bitand (svex-eval (car terms) env)
                  (ts-engine-all-values (cdr terms) env)))))

(local
 (defthmd ts-engine-eval-all
   (equal (svex-eval (m5d-vg-all terms) env) (ts-engine-all-values terms env))
   :hints (("Goal" :induct (len terms)
     :in-theory (e/d (ts-engine-all-values m5d-vg-all svex-eval svexlist-eval
                      svex-apply svex-kind svex-quote->val)
                     (4vec-bitand))))))

(local (defthmd ts-engine-eval-compare
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env)
          (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (e/d (m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
               4vec-< 4vec-concat bool->vec 2vec-p 2vec->val 2vec 4vec 4vec-p) ((tau-system))) :do-not-induct t))))
(local (defthmd ts-engine-eval-select
 (implies (bitp (svex-eval a env))
    (equal (svex-eval (svex-call '? (list a b c)) env)
           (if (equal (svex-eval a env) 1) (svex-eval b env) (svex-eval c env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))
(defun ts-engine-op (env) (svex-eval (car (ts-body-decoder)) env))
(defthmd ts-engine-op-is-the-program-opcode
 (equal (ts-engine-op env) (car (s14-progress-decode (nth 2 (ts-body-state env)) (nth 8 (ts-body-state env)))))
 :hints (("Goal" :use (ts-body-decoder-evaluation (:instance ts-tx-nth-evaluation (n 0) (terms (ts-body-decoder))))
    :in-theory (union-theories '(ts-engine-op nth (:e zp) (:e nfix) (:e len) (:e ts-body-decoder) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defun ts-engine-lut-ready-p (env)
 (let ((data (svex-eval (ts-engine-lut-high-word 0) env)) (ep (svex-eval (ts-engine-core-bit "endpoint_select_q") env)))
  (and (equal (svex-eval (ts-engine-core-bit "exp_valid") env) 1)
       (equal (svex-eval (ts-engine-core-bit "exp_range") env) 0)
       (unsigned-byte-p 31 data) (bitp ep)
       (or (equal ep 1) (and (< 0 data) (< data 1073741825))))))
(defun ts-engine-ready-p (env)
 (let ((op (ts-engine-op env)) (age (svex-eval (ts-launch-observe :age) env)))
   (cond ((and (equal op 9) (equal age 2))
          (and (equal (svex-eval (ts-engine-core-bit "busy_q") env) 0)
               (equal (svex-eval (ts-engine-core-bit "div_valid") env) 0)))
         ((and (equal op 11) (equal age 2))
          (and (equal (svex-eval (ts-launch-word 1 '("core" "root" . "busy_q") nil) env) 0)
               (equal (svex-eval (ts-engine-core-bit "root_valid") env) 0)))
         ((and (equal op 9) (equal age 127))
          (and (equal (svex-eval (ts-engine-core-bit "div_valid") env) 1)
               (equal (svex-eval (ts-engine-core-bit "div_fault") env) 0)))
         ((and (equal op 11) (equal age 127)) (equal (svex-eval (ts-engine-core-bit "root_valid") env) 1))
         ((and (equal op 2) (equal age 2)) (ts-engine-lut-ready-p env))
         (t t))))
(local (defthmd ts-engine-pair-evaluation
  (implies (and (integerp tag) (integerp clock))
    (equal (svex-eval (m5d-vg-all (list (m5d-vg-test '=== op tag) (m5d-vg-test '=== age clock))) env)
      (if (and (equal (svex-eval op env) tag) (equal (svex-eval age env) clock)) 1 0)))
  :hints (("Goal" :in-theory (union-theories '(ts-engine-eval-test ts-engine-eval-all ts-engine-all-values
             ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitand) (:e endp) (:e consp) (:e equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-engine-case-guard-evaluation
  (implies (and (integerp tag) (integerp clock))
    (equal (svex-eval (m5d-vg-imp (m5d-vg-all (list (m5d-vg-test '=== op tag) (m5d-vg-test '=== age clock))) pass) env)
           (if (and (equal (svex-eval op env) tag) (equal (svex-eval age env) clock)) (svex-eval pass env) 1)))
  :hints (("Goal" :use ((:instance ts-engine-eval-imp (a (m5d-vg-all (list (m5d-vg-test '=== op tag) (m5d-vg-test '=== age clock)))) (b pass)))
           :in-theory (union-theories '(ts-engine-pair-evaluation
             ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitand) (:e bitp) (:e endp) (:e consp) (:e equal))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-engine-ready-contacts-imply-hardware-health
 (implies (ts-engine-ready-p env) (equal (svex-eval (ts-engine-healthy-form) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-engine-ready-p ts-engine-lut-ready-p ts-engine-op ts-engine-healthy-form
      ts-engine-case-guard-evaluation ts-engine-eval-all ts-engine-all-values ts-engine-eval-imp ts-engine-eval-test ts-engine-eval-select ts-engine-eval-compare
      ts-row-eval-of-integer unsigned-byte-p integer-range-p bitp endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp) (:e 4vec-bitand) (:e bitp) (:e integerp))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Lift the checked fault equation to whole instruction histories.

(defun ts-engine-active-p (env)
  (and (equal (svex-eval (ts-control-cancel-form) env) 0)
       (equal (svex-eval (ts-launch-observe :busy) env) 1)
       (equal (svex-eval (ts-launch-observe :fault) env) 0)
       (integerp (svex-eval (ts-launch-observe :pc) env))
       (< (svex-eval (ts-launch-observe :pc) env) 99)
       (ts-product-clock-defined-operands-p '(1 1 8 7 9 8 3 3 7 7)
                        (ts-body-cursor-forms (ts-body-cursor-order)) env)))
(local (defthmd ts-engine-active-words-define-pc-and-age
  (implies (ts-engine-active-p env)
     (ts-product-clock-defined-operands-p '(8 7) (list (ts-launch-observe :pc) (ts-launch-observe :age)) env))
  :hints (("Goal" :in-theory (union-theories '(ts-engine-active-p ts-product-clock-defined-operands-p ts-body-cursor-forms
                 ts-body-cursor-order (:e natp) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd ts-engine-lut-is-defined-at-issue
  (implies (and (ts-engine-ready-p env) (equal (ts-engine-op env) 2) (equal (svex-eval (ts-launch-observe :age) env) 2))
   (ts-product-clock-defined-operands-p '(31 1) (list (ts-engine-lut-high-word 0) (ts-engine-core-bit "endpoint_select_q")) env))
  :hints (("Goal" :in-theory (union-theories '(ts-engine-ready-p ts-engine-lut-ready-p ts-product-clock-defined-operands-p
     bitp unsigned-byte-p integer-range-p (:e expt) (:e natp) (:e <) (:e integerp) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-engine-lut-clock-test
 (equal (svex-eval (ts-engine-lut-issue-form) env)
        (if (and (equal (ts-engine-op env) 2) (equal (svex-eval (ts-launch-observe :age) env) 2)) -1 0))
 :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list (car (ts-body-decoder)) 2)) (svex-call '=== (list (ts-launch-observe :age) 2))))))
    :in-theory (union-theories '(ts-engine-lut-issue-form ts-engine-op ts-settings-logical-and-on-booleans
    ts-settings-bools-p ts-settings-all-true-p ts-head-clock-eval-constant-test endp (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-engine-ready-lut-selects-its-word
 (implies (ts-engine-ready-p env) (equal (svex-eval (ts-engine-lut-defined-guard term) env) (svex-eval term env)))
 :hints (("Goal" :use ((:instance ts-head-clock-eval-boolean-mux (test (ts-engine-lut-issue-form))
      (yes (ts-product-clock-guarded '(31 1) (list (ts-engine-lut-high-word 0) (ts-engine-core-bit "endpoint_select_q")) term)) (no term))
      (:instance ts-product-clock-defined-operands-select-the-term (sizes '(31 1))
            (forms (list (ts-engine-lut-high-word 0) (ts-engine-core-bit "endpoint_select_q"))) (body term)))
    :in-theory (union-theories '(ts-engine-lut-defined-guard ts-engine-lut-clock-test ts-engine-lut-is-defined-at-issue
         (:e equal) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-engine-fault-guard-passes
 (implies (and (ts-engine-active-p env) (ts-engine-ready-p env))
          (equal (svex-eval (ts-settings-binary-and (list (svex-call '=== (list (ts-control-cancel-form) 0))
               (svex-call '=== (list (ts-launch-observe :busy) 1))
               (svex-call '< (list (ts-launch-observe :pc) 99))
               (svex-call '=== (list (ts-launch-observe :fault) 0))
               (svex-call '=== (list (ts-engine-healthy-form) 1)))) env) -1))
 :hints (("Goal" :use ((:instance ts-settings-logical-and-on-booleans (forms (list (svex-call '=== (list (ts-control-cancel-form) 0))
               (svex-call '=== (list (ts-launch-observe :busy) 1))
               (svex-call '< (list (ts-launch-observe :pc) 99))
               (svex-call '=== (list (ts-launch-observe :fault) 0))
               (svex-call '=== (list (ts-engine-healthy-form) 1))))))
    :in-theory (union-theories '(ts-engine-active-p ts-engine-ready-contacts-imply-hardware-health
       ts-settings-bools-p ts-settings-all-true-p ts-head-clock-eval-constant-test ts-body-before-head-test
       endp (:e integerp) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e endp) (:e member-equal) (:e binary-+) (:e zp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-engine-healthy-work-cannot-raise-the-core-fault
 (implies (and (ts-engine-active-p env) (ts-engine-ready-p env))
          (equal (svex-eval (ts-launch-output :fault) env) 0))
 :hints (("Goal" :use (ts-engine-healthy-contacts-preclude-a-new-fault
   (:instance ts-product-clock-defined-operands-select-the-term (sizes '(8 7))
     (forms (list (ts-launch-observe :pc) (ts-launch-observe :age)))
     (body (svex-call '?* (list (ts-settings-binary-and (list (svex-call '=== (list (ts-control-cancel-form) 0))
               (svex-call '=== (list (ts-launch-observe :busy) 1))
               (svex-call '< (list (ts-launch-observe :pc) 99))
               (svex-call '=== (list (ts-launch-observe :fault) 0))
               (svex-call '=== (list (ts-engine-healthy-form) 1)))) (ts-engine-lut-defined-guard (ts-launch-output :fault)) 0))))
   (:instance ts-head-clock-eval-boolean-mux (test (ts-settings-binary-and (list (svex-call '=== (list (ts-control-cancel-form) 0))
               (svex-call '=== (list (ts-launch-observe :busy) 1))
               (svex-call '< (list (ts-launch-observe :pc) 99))
               (svex-call '=== (list (ts-launch-observe :fault) 0))
               (svex-call '=== (list (ts-engine-healthy-form) 1))))) (yes (ts-engine-lut-defined-guard (ts-launch-output :fault))) (no 0)))
   :in-theory (union-theories '(ts-engine-live-clock ts-engine-ready-lut-selects-its-word ts-engine-fault-guard-passes
       ts-engine-active-words-define-pc-and-age (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-engine-ready-arithmetic-discharges-the-running-clock-condition
 (implies (and (ts-engine-active-p env) (ts-engine-ready-p env)) (ts-body-running-defined-p env))
 :hints (("Goal" :use (ts-engine-healthy-work-cannot-raise-the-core-fault)
    :in-theory (union-theories '(ts-engine-active-p ts-body-running-defined-p ts-body-running-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defun ts-engine-covered-history-p (pins prior)
 (if (endp pins) t
   (let* ((p (car pins)) (env (ts-row-edge-env (car p) (cadr p) prior)))
     (and (bitp (car p)) (bitp (cadr p)) (ts-engine-active-p env) (ts-engine-ready-p env)
          (ts-body-canonical-active-p (ts-body-state env))
          (ts-engine-covered-history-p (cdr pins) (ts-row-state-after prior p))))))
(defthmd ts-engine-health-suffices-for-a-scheduled-prefix
 (implies (ts-engine-covered-history-p pins prior) (ts-body-covered-prefix-p pins prior))
 :hints (("Goal" :induct (ts-engine-covered-history-p pins prior)
     :in-theory (union-theories '(ts-engine-covered-history-p ts-body-covered-prefix-p
          ts-engine-ready-arithmetic-discharges-the-running-clock-condition endp) (theory 'minimal-theory)))))
(defthmd ts-engine-arithmetic-handshakes-suffice-for-the-program-history
 (implies (ts-engine-covered-history-p pins prior)
    (equal (ts-body-physical-coordinates pins prior) (ts-body-program-coordinates (ts-body-current pins prior) pins)))
 :hints (("Goal" :use (ts-body-every-covered-prefix-follows-the-independent-program ts-engine-health-suffices-for-a-scheduled-prefix)
    :in-theory (theory 'minimal-theory) :do-not-induct t)))

(defun ts-engine-status-clock-p (op age)
  (or (and (equal age 2) (member-equal op '(2 9 11)))
      (and (equal age 127) (member-equal op '(9 11)))))
(defthmd ts-engine-ordinary-clocks-do-not-require-engine-status
 (implies (not (ts-engine-status-clock-p (ts-engine-op env) (svex-eval (ts-launch-observe :age) env)))
          (ts-engine-ready-p env))
 :hints (("Goal" :in-theory (union-theories '(ts-engine-status-clock-p ts-engine-ready-p member-equal
      car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd ts-engine-ordinary-fitted-clocks-advance-without-arithmetic-assumptions
 (let* ((before (ts-row-edge-env rst rx prior)) (s (ts-body-state before))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
  (implies (and (bitp rst) (bitp rx) (ts-engine-active-p before) (ts-body-canonical-active-p s)
                (not (ts-engine-status-clock-p (ts-engine-op before) (svex-eval (ts-launch-observe :age) before))))
    (and (equal (svex-eval (ts-launch-observe :fault) after) 0)
         (equal (ts-body-state after) (ts-body-next-coordinate s)))))
 :hints (("Goal" :use (ts-body-fitted-clock-advances-the-program-and-decrements-the-budget
          (:instance ts-launch-the-physical-cursor-observes-each-update (field :fault))
          (:instance ts-engine-ordinary-clocks-do-not-require-engine-status (env (ts-row-edge-env rst rx prior)))
          (:instance ts-engine-healthy-work-cannot-raise-the-core-fault (env (ts-row-edge-env rst rx prior)))
          (:instance ts-engine-ready-arithmetic-discharges-the-running-clock-condition (env (ts-row-edge-env rst rx prior))))
        :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
