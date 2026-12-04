(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-region-logic" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-half-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "divider-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-direct-root-physical-fields*
 '(("busy_q" ("core" . "busy_q_0") 1)
   ("iteration_q" ("core" "root" . "iteration_q") 5)
   ("radicand_shift_q" ("core" "root" . "radicand_shift_q") 46)
   ("remainder_q" ("core" "root" . "remainder_q") 45)
   ("root_q" ("core" "root" . "root_q") 23)
   ("response_valid_o" ("core" . "root_valid") 1)
   ("response_result_o" ("core" . "root_value") 23)))

(defconst *s14-direct-div-physical-fields*
 '(("busy_q" ("core" . "busy_q") 1)
   ("iteration_q" ("core" "divider" . "iteration_q") 6)
   ("negative_q" ("core" "divider" . "negative_q") 1)
   ("divide_by_zero_q" ("core" "divider" . "divide_by_zero_q") 1)
   ("divisor_q" ("core" "divider" . "divisor_q") 64)
   ("dividend_shift_q" ("core" "divider" . "dividend_shift_q") 64)
   ("quotient_q" ("core" "divider" . "quotient_q") 63)
   ("remainder_q" ("core" "divider" . "remainder_q") 64)
   ("response_valid_o" ("core" . "div_valid") 1)
   ("response_result_o" ("core" . "quotient") 64)
   ("response_fault_o" ("core" . "div_fault") 1)))

(defun s14-slow-direct-old-env (fields)
 (if (endp fields) nil
  (acons (caar fields) (s14-public-previous-term (car fields))
         (s14-slow-direct-old-env (cdr fields)))))

(defun s14-slow-direct-actual-words (fields)
 (if (endp fields) nil
  (cons (s14-public-risen-term (car fields))
        (s14-slow-direct-actual-words (cdr fields)))))

(defun s14-slow-direct-expected-words (fields terms)
 (if (endp fields) nil
  (cons (s14-public-limit-term (caddar fields) (car terms))
        (s14-slow-direct-expected-words (cdr fields) (cdr terms)))))

(defun s14-slow-direct-expected (fields terms)
 (b* ((constants '(("rst_n" . 1) ("cancel_i" . 0) ("request_valid_i" . 0)
                  ("request_value_i" . 0) ("request_numerator_i" . 0)
                  ("request_denominator_i" . 0) ("response_ready_i" . 0)
                  ("response_fault_o" . 0)))
      (rename (append (s14-slow-direct-old-env fields) constants)))
  (with-fast-alist rename
    (s14-slow-direct-expected-words fields (svexlist-rewrite-top (svexlist-subst terms rename))))))

(defun s14-direct-constant (spec)
 (if (endp spec) t
  (and (svex-lookup (s14-public-register-key (cadar spec)) (car (s14-machine-tables)))
       (s14-direct-constant (cdr spec)))))

(assert-event (and (s14-direct-constant *s14-direct-root-physical-fields*)
                   (s14-direct-constant *s14-direct-div-physical-fields*)))

(defun s14-slow-direct-eq (left right)
 (svex-call '=== (list left right)))

(defun s14-direct-running-core ()
 (svex-call 'bitand (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
   (svex-call 'bitand (list
      (s14-slow-direct-eq (s14-snapshot-pre-projection "chip/service/core/n216_7") 1)
      (svex-call 'bitand (list
      (s14-slow-direct-eq (s14-snapshot-pre-projection "chip/service/core/busy_Z") 1)
      (s14-slow-direct-eq (s14-snapshot-pre-projection "chip/service/core/fault") 0))))))))

(defun s14-direct-tick-guard (busy-field valid-field)
 (svex-call 'bitand (list (s14-direct-running-core)
   (svex-call 'bitand (list
    (s14-slow-direct-eq (s14-public-previous-term busy-field) 1)
    (s14-slow-direct-eq (s14-public-previous-term valid-field) 0))))))

(defun s14-direct-root-tick-guard ()
 (s14-direct-tick-guard (nth 0 *s14-direct-root-physical-fields*)
                        (nth 5 *s14-direct-root-physical-fields*)))

(defun s14-direct-div-tick-guard ()
 (s14-direct-tick-guard (nth 0 *s14-direct-div-physical-fields*)
                        (nth 8 *s14-direct-div-physical-fields*)))

(defun s14-slow-direct-error (guard actual expected)
 (svex-rewrite-top
    (s14-public-limit-term 1
      (s14-slow-direct-eq (svex-call 'bitand (list (s14-slow-direct-eq guard 1)
                            (s14-snapshot-difference-term actual expected))) 1))))

(local (defthmd s14-slow-direct-error-detects-inequality-on-the-live-edge
 (implies (equal (svex-eval guard env) 1)
    (equal (svex-eval (s14-slow-direct-error guard actual expected) env)
           (if (equal (svex-eval actual env) (svex-eval expected env)) 0 1)))
 :hints (("Goal"
     :in-theory (enable s14-slow-direct-error s14-slow-direct-eq s14-public-limit-term
                        s14-snapshot-difference-is-physical-four-valued-inequality
                        svex-rewrite-top-correct svex-eval svexlist-eval svex-apply
                        4vec-=== 4vec-equiv bool->vec)
     :do-not-induct t))))

(defthmd s14-native-verified-live-clock-word-agreement
 (implies (and (equal (svex-eval guard env) 1)
               (svar-boolmasks-p bools) (svex-env-boolmasks-ok env bools)
               (s14-snapshot-verified-proof (s14-slow-direct-error guard actual expected) bools proof))
   (equal (svex-eval actual env) (svex-eval expected env)))
 :hints (("Goal"
     :use (s14-slow-direct-error-detects-inequality-on-the-live-edge
           (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                     (term (s14-slow-direct-error guard actual expected))))
     :in-theory (theory 'minimal-theory))))

(defun s14-iterative-used-bit-masks (entries)
  (if (endp entries) nil
    (acons (caar entries) (bitops::sparseint-val (cdar entries))
           (s14-iterative-used-bit-masks (cdr entries)))))

(defun s14-slow-check-direct-word (name guard fields index terms)
 (declare (xargs :mode :program))
 (b* ((left `(nth ,index (s14-slow-direct-actual-words ,fields)))
      (right `(nth ,index (s14-slow-direct-expected ,fields (cdr ,terms)))))
   `(make-event
      (b* ((bad (s14-slow-direct-error ,guard ,left ,right))
           (masks (s14-iterative-used-bit-masks (svexlist-variable-mask-alist (list bad))))
           (proof (s14-snapshot-checked-region-certificate bad masks)))
        (value (list 'defthmd ',name
          (list 'implies (list 'and '(equal (svex-eval ,guard env) 1)
                               (list 'svex-env-boolmasks-ok 'env (list 'quote masks)))
                '(equal (svex-eval ,left env) (svex-eval ,right env)))
          :hints
          (list (list "Goal"
                 :use (list (list :instance 's14-native-verified-live-clock-word-agreement
                           '(guard ,guard) '(actual ,left) '(expected ,right)
                           (list 'bools (list 'quote masks)) (list 'proof (list 'quote proof))))
                 :in-theory '(union-theories '((:e svar-boolmasks-p) (:e s14-slow-direct-error)
                                       (:e s14-snapshot-verified-proof) (:e s14-slow-direct-actual-words)
                                       (:e s14-slow-direct-expected) (:e nth) (:e cdr)
                                       (:e s14-direct-root-tick-guard) (:e s14-direct-div-tick-guard))
                                       (theory 'minimal-theory)) :do-not-induct t))))))))

(defmacro s14-direct-root-word (name index)
 (s14-slow-check-direct-word name '(s14-direct-root-tick-guard) '*s14-direct-root-physical-fields*
                                  index '*s14-root-exprs*))

(defmacro s14-direct-divider-word (name index)
 (s14-slow-check-direct-word name '(s14-direct-div-tick-guard) '*s14-direct-div-physical-fields*
                                  index '*s14-div-exprs*))

(s14-direct-root-word s14-exact-native-root-busy-on-a-live-tick 0)
(s14-direct-root-word s14-exact-native-root-iteration-on-a-live-tick 1)
(s14-direct-root-word s14-exact-native-root-radicand-on-a-live-tick 2)
(s14-direct-root-word s14-exact-native-root-remainder-on-a-live-tick 3)
(s14-direct-root-word s14-exact-native-root-partial-result-on-a-live-tick 4)
(s14-direct-root-word s14-exact-native-root-valid-on-a-live-tick 5)
(s14-direct-root-word s14-exact-native-root-result-on-a-live-tick 6)

(s14-direct-divider-word s14-exact-native-divider-busy-on-a-live-tick 0)
(s14-direct-divider-word s14-exact-native-divider-iteration-on-a-live-tick 1)
(s14-direct-divider-word s14-exact-native-divider-sign-on-a-live-tick 2)
(s14-direct-divider-word s14-exact-native-divider-zero-on-a-live-tick 3)
(s14-direct-divider-word s14-exact-native-divider-denominator-on-a-live-tick 4)
(s14-direct-divider-word s14-exact-native-divider-numerator-on-a-live-tick 5)
(s14-direct-divider-word s14-exact-native-divider-partial-result-on-a-live-tick 6)
(s14-direct-divider-word s14-exact-native-divider-remainder-on-a-live-tick 7)
(s14-direct-divider-word s14-exact-native-divider-valid-on-a-live-tick 8)
(s14-direct-divider-word s14-exact-native-divider-result-on-a-live-tick 9)
(s14-direct-divider-word s14-exact-native-divider-fault-on-a-live-tick 10)
