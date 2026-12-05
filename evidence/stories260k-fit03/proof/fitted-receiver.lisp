(in-package "SV")
(include-book "fitted-contact"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-rx" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))

(defun ts-register-equation (name)
  (b* ((table (ts-machine-tables))
       (rhs (svex-lookup (s14-public-register-key name) (car table))))
    (s14-public-rising-form (or rhs (svex-quote (4vec-x))) (car table) (caddr table))))

(defun ts-receiver-equation (index)
  (let ((field (nth index *s14-public-rx-fields*)))
    (s14-public-limit-term (caddr field) (ts-register-equation (cadr field)))))

(defun ts-receiver-prove-word (index name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-receiver-equation index))
       (rhs (s14-public-rx-expected-term index))
       ; The miter leaves all other variables unconstrained, including delayed
       ; nets retained syntactically in dead arms of the clocked equations.
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs)
                                             *s14-receiver-state-masks*)))
    (value
     `(defthmd ,name
        (implies (svex-env-boolmasks-ok env *s14-receiver-state-masks*)
                 (equal (svex-eval (ts-receiver-equation ,index) env)
                        (svex-eval (s14-public-rx-expected-term ,index) env)))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-receiver-equation ,index))
                                  (rhs (s14-public-rx-expected-term ,index))
                                  (masks *s14-receiver-state-masks*) (proof ',proof)))
                 :in-theory (union-theories '((:e ts-receiver-equation)
                    (:e s14-public-rx-expected-term) (:e s14-public-bit-difference)
                    (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory)) :do-not-induct t))))))

(make-event (ts-receiver-prove-word 0 'ts-fitted-rx-mode-transition state))
(make-event (ts-receiver-prove-word 1 'ts-fitted-rx-counter-transition state))
(make-event (ts-receiver-prove-word 2 'ts-fitted-rx-bit-index-transition state))
(make-event (ts-receiver-prove-word 3 'ts-fitted-rx-shift-transition state))
(make-event (ts-receiver-prove-word 4 'ts-fitted-rx-meta-transition state))
(make-event (ts-receiver-prove-word 5 'ts-fitted-rx-sync-transition state))
(make-event (ts-receiver-prove-word 6 'ts-fitted-rx-valid-transition state))
(make-event (ts-receiver-prove-word 7 'ts-fitted-rx-byte-transition state))
