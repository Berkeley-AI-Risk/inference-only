(in-package "SV")
(include-book "native-exp-latch-request-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-state-forms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-exp-lane-boolean-masks (lanes)
  (if (zp lanes) nil
    (acons (s14-exp-disabled-lane-register (1- lanes) "bp_reg_sync") 15
           (s14-exp-lane-boolean-masks (1- lanes)))))

(defconst *s14-exp-request-shadow-input-masks*
  (s14-cursor-merge-mask-lists
    (append (s14-exp-lane-boolean-masks 8)
            (s14-public-width-masks '((nil ("core" "exponential" . "VCC") 1)
                                      (nil ("core" . "exp_valid") 1)
                                      (nil ("core" . "exp_range") 1)
                                      (nil ("core" . "endpoint_select_q") 1))))
    *s14-exp-operand-prior-masks*))

(defund s14-exp-shadow-released-request ()
  (m5d-kv-specialize (s14-exp-native-next-request)))

(defund s14-exp-checked-shadow-register (name)
  (s14-public-unsigned-check 1
    (m5d-kv-specialize
      (s14-public-risen-term (list nil (list* "core" "exponential" name) 1)))))

(defun s14-check-exp-shadow-type-on-request (contact name)
  (declare (xargs :mode :program))
  (b* ((actual (s14-exp-checked-shadow-register contact))
       (guard (s14-exp-shadow-released-request))
       (error (s14-slow-direct-error guard actual -1))
       (proof (s14-snapshot-checked-region-certificate error *s14-exp-request-shadow-input-masks*)))
    `(defthmd ,name
       (implies (and (equal (svex-eval (s14-exp-shadow-released-request) env) 1)
                     (svex-env-boolmasks-ok env *s14-exp-request-shadow-input-masks*))
         (equal (svex-eval (s14-exp-checked-shadow-register ,contact) env) -1))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                  (guard (s14-exp-shadow-released-request))
                  (actual (s14-exp-checked-shadow-register ,contact))
                  (expected -1) (bools *s14-exp-request-shadow-input-masks*) (proof ',proof)))
         :in-theory (union-theories '((:e s14-exp-shadow-released-request)
                (:e s14-exp-checked-shadow-register) (:e s14-slow-direct-error)
                (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
               (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-check-exp-shadow-type-on-request
                     "range_fault_o_5" 's14-request-types-the-real-exp-range-shadow)))
(make-event (value (s14-check-exp-shadow-type-on-request
                     "n217_6" 's14-request-types-the-real-exp-result-shadow)))
