(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qa-the-query-key-and-value-ports-write-at-the-authorized-retirements-and-rotary-destinations
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pc (svex-eval (ts-launch-observe :pc) env)) (row (svex-eval (ts-gain-row) env)) (dest (ts-qa-destination bank pc row)))
 (implies (and (member-equal bank *ts-qa-banks*) (booleanp high) (ts-qa-clock-p env))
  (and (equal (svex-eval (ts-qa-enable bank high) env) (if (ts-qa-write-p bank env) 1 0))
       (implies (ts-qa-write-p bank env) (equal (svex-eval (ts-qa-base bank high) env) (* 32 dest)))))))
  (equal (getpropc 'ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (data (svex-eval (ts-head-score-word-form "head_score" 40) env))
        (row (ts-qa-destination bank (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-gain-row) env)))
        (store (and (ts-qa-write-p bank env) (equal row probe))))
  (implies (and (ts-qn-bits-p p) (member-equal bank *ts-qa-banks*) (ts-qa-clock-p env) (unsigned-byte-p 9 probe))
     (equal (ts-fr-word bank probe (ts-row-state-after prior p))
            (if store (4vec-concat 40 data 0) (ts-fr-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-memory-writes-events-match)
