(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-exp-issue-delivers-a-valid-bounded-response
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-exp-core-guard) env) 1)
    (and (equal (svex-eval (ts-exp-field "exp_valid" t) env) (svex-eval (ts-exp-issue) env))
         (equal (svex-eval (ts-exp-field "exp_range" t) env) 0)
         (equal (svex-eval (s14-public-unsigned-check 1 (ts-exp-field "endpoint_select_q" t)) env) -1)
         (equal (svex-eval (s14-public-unsigned-check 31 (ts-exp-next-payload 0)) env) -1)
         (equal (svex-eval (ts-slow-select (ts-exp-issue) (ts-exp-legal-payload t) 1) env) 1))))))

(in-package "ACL2")
(value-triple :sampled-fitted-exponential-response-events-match)
