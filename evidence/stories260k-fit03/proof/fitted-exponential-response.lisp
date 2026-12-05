; One fitted body clock of the synchronous exponential lookup used at PCs 48 and 76.
(in-package "SV")
(include-book "fitted-divider-fault-history"
  :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-exp-field (name next) (ts-launch-word 1 (cons "core" name) next))
(defun ts-exp-next-payload (bank)
  (declare (xargs :measure (nfix (- 7 (nfix bank)))))
  (let* ((width (if (and (natp bank) (< bank 7)) 4 3))
         (part (ts-launch-word width (list* "core" "exponential"
                  (concatenate 'string "value_mem_value_mem_0_" (str::natstr (if (equal width 3) 7 bank)) "_s") "bp_reg_sync") t)))
    (if (equal width 3) part (svex-call 'concat (list 4 part (ts-exp-next-payload (1+ bank)))))))
(defun ts-exp-issue ()
 (m5d-vg-all (list (m5d-vg-test '=== (ts-launch-observe :busy) 1) (m5d-vg-test '=== (ts-launch-observe :fault) 0)
      (m5d-vg-test '=== (car (ts-body-decoder)) 2) (m5d-vg-test '=== (ts-launch-observe :age) 1)
      (m5d-vg-test '=== (ts-control-cancel-form) 0))))
(defun ts-exp-in-range (word)
 (m5d-vg-all (list (m5d-vg-test '< 0 word) (m5d-vg-test '< word 1073741825))))
(defun ts-exp-legal-payload (next)
 (let ((word (if next (ts-exp-next-payload 0) (ts-engine-lut-high-word 0))))
  (ts-slow-select (ts-exp-field "endpoint_select_q" next) 1 (ts-exp-in-range word))))

(defun ts-exp-ss-source () (ts-launch-word 48 '("core" . "ss_operand") nil))

(defun ts-exp-core-guard ()
 (let ((endpoint (ts-exp-field "endpoint_select_q" nil))
       (valid (ts-exp-field "exp_valid" nil)))
   (m5d-vg-all
    (list (ts-product-clock-guard-defined '(8 7 1 1 31)
           (list (ts-launch-observe :pc) (ts-launch-observe :age)
                 endpoint valid (ts-engine-lut-high-word 0)))
          (m5d-vg-test '< (ts-launch-observe :pc) 99)
          (m5d-vg-test '=== (ts-launch-observe :busy) 1)
          (m5d-vg-test '=== (ts-launch-observe :fault) 0)
          (m5d-vg-test '=== (ts-control-cancel-form) 0)
          (m5d-vg-test '=== (ts-exp-field "exp_range" nil) 0)
          (ts-slow-select valid (ts-exp-legal-payload nil) 1)
          (ts-slow-select (ts-exp-issue)
            (ts-product-clock-guard-defined '(64 48) (list (ts-div-source :a) (ts-exp-ss-source))) 1)))))

(defun ts-exp-core-output (field fitted)
 (case field
   (:valid (if fitted (ts-exp-field "exp_valid" t) (ts-exp-issue)))
   (:range (if fitted (ts-exp-field "exp_range" t) 0))
   (:endpoint (if fitted (s14-public-unsigned-check 1 (ts-exp-field "endpoint_select_q" t)) -1))
   (:payload (if fitted (s14-public-unsigned-check 31 (ts-exp-next-payload 0)) -1))
   (otherwise (if fitted (ts-slow-select (ts-exp-issue) (ts-exp-legal-payload t) 1) 1))))

(defun ts-exp-qualify (form)
  (svex-call '?* (list (svex-call '=== (list (ts-exp-core-guard) 1)) form 0)))

(defthmd ts-exp-guard-selects-the-output
  (implies (equal (svex-eval (ts-exp-core-guard) env) 1)
           (equal (svex-eval (ts-exp-qualify form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-probability-true-guard-selects-the-expression
                         (en (ts-exp-core-guard)) (rhs form)))
           :in-theory (union-theories '(ts-exp-qualify) (theory 'minimal-theory)))))

(local
 (defun ts-exp-prove-output (field name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((a (ts-exp-core-output field t)) (b (ts-exp-core-output field nil))
       (lhs (ts-exp-qualify a)) (rhs (ts-exp-qualify b))
       (checked (intern-in-package-of-symbol (concatenate 'string (symbol-name name) "-QUALIFIED") name))
       (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(progn
        (local (defthmd ,checked
          (equal (svex-eval (ts-exp-qualify (ts-exp-core-output ',field t)) env)
                 (svex-eval (ts-exp-qualify (ts-exp-core-output ',field nil)) env))
          :hints (("Goal"
            :use ((:instance s14-public-verified-outputs-agree
                   (lhs (ts-exp-qualify (ts-exp-core-output ',field t)))
                   (rhs (ts-exp-qualify (ts-exp-core-output ',field nil)))
                   (masks nil) (proof ',pf)))
            :in-theory (union-theories
              '((:e ts-exp-core-output) (:e ts-exp-qualify) (:e s14-public-bit-difference)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                ts-sampler-no-masks-allow-any-environment (:e equal))
              (theory 'minimal-theory))
            :do-not '(preprocess) :do-not-induct t))))
        (defthmd ,name
          (implies (equal (svex-eval (ts-exp-core-guard) env) 1)
                   (equal (svex-eval (ts-exp-core-output ',field t) env)
                          (svex-eval (ts-exp-core-output ',field nil) env)))
          :hints (("Goal" :use (,checked)
                   :in-theory (union-theories '(ts-exp-guard-selects-the-output)
                                              (theory 'minimal-theory))
                   :do-not '(preprocess) :do-not-induct t))))))))

(make-event (ts-exp-prove-output :valid 'ts-exp-checked-valid-output state))
(make-event (ts-exp-prove-output :range 'ts-exp-checked-range-output state))
(make-event (ts-exp-prove-output :endpoint 'ts-exp-checked-endpoint-output state))
(make-event (ts-exp-prove-output :payload 'ts-exp-checked-payload-output state))
(make-event (ts-exp-prove-output :accepted 'ts-exp-checked-accepted-output state))
(defthmd ts-exp-issue-delivers-a-valid-bounded-response
  (implies (equal (svex-eval (ts-exp-core-guard) env) 1)
    (and (equal (svex-eval (ts-exp-field "exp_valid" t) env) (svex-eval (ts-exp-issue) env))
         (equal (svex-eval (ts-exp-field "exp_range" t) env) 0)
         (equal (svex-eval (s14-public-unsigned-check 1 (ts-exp-field "endpoint_select_q" t)) env) -1)
         (equal (svex-eval (s14-public-unsigned-check 31 (ts-exp-next-payload 0)) env) -1)
         (equal (svex-eval (ts-slow-select (ts-exp-issue) (ts-exp-legal-payload t) 1) env) 1)))
  :hints (("Goal"
           :use (ts-exp-checked-valid-output
                 ts-exp-checked-range-output
                 ts-exp-checked-endpoint-output
                 ts-exp-checked-payload-output
                 ts-exp-checked-accepted-output)
           :in-theory (union-theories '(ts-exp-core-output ts-row-eval-of-integer
                                        (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
