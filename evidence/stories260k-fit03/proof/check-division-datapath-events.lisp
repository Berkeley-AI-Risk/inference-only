(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qd-the-fitted-request-initializes-the-restoring-divider
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-qd-enable :issue) env) 1)
   (and (equal (svex-eval (ts-qd-reg :divisor t) env) (svex-eval (ts-qd-issued :divisor) env))
        (equal (svex-eval (ts-qd-reg :sign t) env) (svex-eval (ts-qd-issued :sign) env))
        (equal (svex-eval (ts-qd-reg :zero t) env) (svex-eval (ts-qd-issued :zero) env))
        (equal (svex-eval (ts-qd-reg :shift t) env) (svex-eval (ts-qd-issued :shift) env))
        (equal (svex-eval (ts-qd-reg :q t) env) (svex-eval (ts-qd-issued :q) env))
        (equal (svex-eval (ts-qd-reg :remainder t) env) (svex-eval (ts-qd-issued :remainder) env)))))
  (equal (getpropc 'ts-qd-the-fitted-digit-advances-the-restoring-division
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-qd-enable :tick) env) 1)
   (and (equal (svex-eval (ts-qd-reg :divisor t) env) (svex-eval (ts-qd-tick-value :divisor) env))
        (equal (svex-eval (ts-qd-reg :sign t) env) (svex-eval (ts-qd-tick-value :sign) env))
        (equal (svex-eval (ts-qd-reg :zero t) env) (svex-eval (ts-qd-tick-value :zero) env))
        (equal (svex-eval (ts-qd-reg :shift t) env) (svex-eval (ts-qd-tick-value :shift) env))
        (equal (svex-eval (ts-qd-reg :q t) env) (svex-eval (ts-qd-tick-value :q) env))
        (equal (svex-eval (ts-qd-reg :remainder t) env) (svex-eval (ts-qd-tick-value :remainder) env)))))
  (equal (getpropc 'ts-qd-the-last-digit-produces-the-signed-rounded-answer
                   'acl2::untranslated-theorem nil (w state))
         '(implies (equal (svex-eval (ts-qd-enable :final) env) 1)
    (equal (svex-eval (ts-qd-answer t) env) (svex-eval (ts-qd-tick-value :answer) env))))
  (equal (getpropc 'ts-qd-the-completed-answer-is-held-until-the-final-normalization-store
                   'acl2::untranslated-theorem nil (w state))
         '(and (implies (equal (svex-eval (ts-qd-enable :held) env) 1)
         (equal (svex-eval (ts-qd-answer t) env) (svex-eval (ts-qd-answer nil) env)))
      (implies (equal (svex-eval (ts-qd-enable :store) env) 1)
         (equal (svex-eval (ts-norm-a "a_q" t) env) (svex-eval (ts-qd-answer nil) env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-division-datapath-events-match)
